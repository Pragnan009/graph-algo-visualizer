// ==========================================
// DOM Elements & App State
// ==========================================
const canvas = document.getElementById("graphCanvas");
const ctx = canvas.getContext("2d");
const statusBar = document.getElementById("status-bar");
const toolButtons = document.querySelectorAll(".tool-btn");
const directionToggle = document.getElementById("direction-toggle");
const weightToggle = document.getElementById("weight-toggle");
const algorithmSelect = document.getElementById("algorithm-select");
const resetVisBtn = document.getElementById("reset-vis-btn");
const clearBtn = document.getElementById("clear-btn");

const NODE_RADIUS = 22;

const COLORS = {
  node: {
    default: { fill: "#1e293b", stroke: "#64748b", text: "#f8fafc" },
    start: { fill: "#10b981", stroke: "#34d399", text: "#022c22" },
    end: { fill: "#ef4444", stroke: "#f87171", text: "#ffffff" },
    visiting: { fill: "#f59e0b", stroke: "#fbbf24", text: "#0f172a" },
    visited: { fill: "#3b82f6", stroke: "#60a5fa", text: "#ffffff" },
    path: { fill: "#8b5cf6", stroke: "#a78bfa", text: "#ffffff" }
  },
  edge: {
    default: "#475569",
    active: "#f59e0b",
    relaxed: "#3b82f6",
    mst: "#10b981",
    path: "#a855f7",
    rejected: "#ef4444"
  },
  selectionRing: "#38bdf8",
  previewLine: "#38bdf8",
  weightBg: "#0f172a",
  weightText: "#e2e8f0"
};

let currentMode = "add-node";
let isDirected = true;
let isWeighted = true;

// Interactive Editor State
let startNodeId = null;
let endNodeId = null;
let edgeStartNode = null;
let draggingNode = null;
let dragOffset = { x: 0, y: 0 };
let mousePos = { x: 0, y: 0 };

const modeMessages = {
  "add-node": "Mode: Add Node — Click empty space to place a node. Double-click any edge to edit its weight.",
  "add-edge": "Mode: Add Edge — Click a source node, then a target node. Press Esc to cancel.",
  move: "Mode: Move — Drag any node to reposition it.",
  delete: "Mode: Delete — Click any node or edge to remove it.",
  "set-endpoints": "Mode: Start / End — Left-click a node for Start (green), Right-click or Shift+Click for End (red)."
};

// ==========================================
// Graph Data Structure
// ==========================================
class Graph {
  constructor() {
    this.nodes = [];
    this.edges = [];
    this.nextNodeId = 0;
    this.nextEdgeId = 0;
  }

  static indexToLabel(index) {
    let label = "";
    let n = index;
    do {
      label = String.fromCharCode(65 + (n % 26)) + label;
      n = Math.floor(n / 26) - 1;
    } while (n >= 0);
    return label;
  }

  addNode(x, y) {
    const id = this.nextNodeId++;
    const node = {
      id,
      label: Graph.indexToLabel(id),
      x,
      y,
      state: "default",
      distance: null
    };
    this.nodes.push(node);
    return node;
  }

  addEdge(fromId, toId, weight = 1, directed = false) {
    if (fromId === toId) return null;

    const duplicate = this.edges.find((e) =>
      directed
        ? e.from === fromId && e.to === toId
        : (e.from === fromId && e.to === toId) || (e.from === toId && e.to === fromId)
    );

    if (duplicate) {
      duplicate.weight = weight;
      return duplicate;
    }

    const edge = {
      id: this.nextEdgeId++,
      from: fromId,
      to: toId,
      weight,
      state: "default"
    };
    this.edges.push(edge);
    return edge;
  }

  getNodeById(id) {
    return this.nodes.find((n) => n.id === id);
  }

  removeNode(id) {
    this.nodes = this.nodes.filter((n) => n.id !== id);
    this.edges = this.edges.filter((e) => e.from !== id && e.to !== id);
  }

  removeEdge(id) {
    this.edges = this.edges.filter((e) => e.id !== id);
  }

  getAdjacencyList(directed, weighted) {
    const adj = new Map();
    for (const node of this.nodes) {
      adj.set(node.id, []);
    }

    for (const edge of this.edges) {
      const weight = weighted ? edge.weight : 1;
      adj.get(edge.from).push({ to: edge.to, weight, edgeId: edge.id });
      if (!directed) {
        adj.get(edge.to).push({ to: edge.from, weight, edgeId: edge.id });
      }
    }
    return adj;
  }

  resetVisualStates() {
    for (const node of this.nodes) {
      if (node.id === startNodeId) {
        node.state = "start";
      } else if (node.id === endNodeId) {
        node.state = "end";
      } else {
        node.state = "default";
      }
      node.distance = null;
    }
    for (const edge of this.edges) {
      edge.state = "default";
    }
  }

  clear() {
    this.nodes = [];
    this.edges = [];
    this.nextNodeId = 0;
    this.nextEdgeId = 0;
  }
}

const graph = new Graph();

// ==========================================
// Geometry & Hit-Testing Helpers
// ==========================================
function getCanvasCoords(e) {
  const rect = canvas.getBoundingClientRect();
  return {
    x: e.clientX - rect.left,
    y: e.clientY - rect.top
  };
}

function getNodeAt(x, y) {
  // Check in reverse order so top-most rendered node wins
  for (let i = graph.nodes.length - 1; i >= 0; i--) {
    const node = graph.nodes[i];
    if (Math.hypot(x - node.x, y - node.y) <= NODE_RADIUS) {
      return node;
    }
  }
  return null;
}

function getEdgeCurveControlPoint(fromNode, toNode) {
  const dx = toNode.x - fromNode.x;
  const dy = toNode.y - fromNode.y;
  const dist = Math.hypot(dx, dy) || 1;
  const curveOffset = 32;
  const midX = (fromNode.x + toNode.x) / 2;
  const midY = (fromNode.y + toNode.y) / 2;
  const nx = -dy / dist;
  const ny = dx / dist;
  return {
    x: midX + nx * curveOffset,
    y: midY + ny * curveOffset
  };
}

function distToSegment(px, py, x1, y1, x2, y2) {
  const dx = x2 - x1;
  const dy = y2 - y1;
  const lenSq = dx * dx + dy * dy;
  if (lenSq === 0) return Math.hypot(px - x1, py - y1);

  let t = ((px - x1) * dx + (py - y1) * dy) / lenSq;
  t = Math.max(0, Math.min(1, t));
  const projX = x1 + t * dx;
  const projY = y1 + t * dy;
  return Math.hypot(px - projX, py - projY);
}

function distToQuadraticCurve(px, py, p0, cp, p1) {
  let minDist = Infinity;
  const steps = 20;
  let prevX = p0.x;
  let prevY = p0.y;

  for (let i = 1; i <= steps; i++) {
    const t = i / steps;
    const inv = 1 - t;
    const curX = inv * inv * p0.x + 2 * inv * t * cp.x + t * t * p1.x;
    const curY = inv * inv * p0.y + 2 * inv * t * cp.y + t * t * p1.y;

    const d = distToSegment(px, py, prevX, prevY, curX, curY);
    if (d < minDist) minDist = d;

    prevX = curX;
    prevY = curY;
  }
  return minDist;
}

function getEdgeAt(x, y, threshold = 10) {
  for (let i = graph.edges.length - 1; i >= 0; i--) {
    const edge = graph.edges[i];
    const fromNode = graph.getNodeById(edge.from);
    const toNode = graph.getNodeById(edge.to);
    if (!fromNode || !toNode) continue;

    const hasReverse =
      isDirected &&
      graph.edges.some((e) => e.from === edge.to && e.to === edge.from);

    let distance;
    if (hasReverse) {
      const cp = getEdgeCurveControlPoint(fromNode, toNode);
      distance = distToQuadraticCurve(x, y, fromNode, cp, toNode);
    } else {
      distance = distToSegment(x, y, fromNode.x, fromNode.y, toNode.x, toNode.y);
    }

    if (distance <= threshold) {
      return edge;
    }
  }
  return null;
}

function promptForWeight(defaultWeight = 1) {
  const input = window.prompt(
    "Enter edge weight (negative numbers allowed for Bellman-Ford):",
    String(defaultWeight)
  );
  if (input === null) return null;

  const parsed = Number(input.trim());
  if (input.trim() === "" || !Number.isFinite(parsed)) {
    statusBar.textContent = "Invalid weight entered. Please enter a valid number.";
    return null;
  }
  return parsed;
}

function setStartNode(node) {
  if (startNodeId !== null) {
    const prev = graph.getNodeById(startNodeId);
    if (prev) prev.state = "default";
  }
  if (endNodeId === node.id) {
    endNodeId = null;
  }
  startNodeId = node.id;
  node.state = "start";
  statusBar.textContent = `Start node set to ${node.label}.`;
}

function setEndNode(node) {
  if (endNodeId !== null) {
    const prev = graph.getNodeById(endNodeId);
    if (prev) prev.state = "default";
  }
  if (startNodeId === node.id) {
    startNodeId = null;
  }
  endNodeId = node.id;
  node.state = "end";
  statusBar.textContent = `End (target) node set to ${node.label}.`;
}

// ==========================================
// Canvas Renderer
// ==========================================
function drawArrowhead(tipX, tipY, angle, color) {
  const headLength = 11;
  const spread = Math.PI / 6;

  ctx.save();
  ctx.fillStyle = color;
  ctx.beginPath();
  ctx.moveTo(tipX, tipY);
  ctx.lineTo(
    tipX - headLength * Math.cos(angle - spread),
    tipY - headLength * Math.sin(angle - spread)
  );
  ctx.lineTo(
    tipX - headLength * Math.cos(angle + spread),
    tipY - headLength * Math.sin(angle + spread)
  );
  ctx.closePath();
  ctx.fill();
  ctx.restore();
}

function drawWeightBadge(x, y, weight, borderColor) {
  const text = String(weight);
  ctx.save();
  ctx.font = "600 12px system-ui, sans-serif";
  const textWidth = ctx.measureText(text).width;
  const padX = 6;
  const boxWidth = Math.max(22, textWidth + padX * 2);
  const boxHeight = 20;

  ctx.fillStyle = COLORS.weightBg;
  ctx.strokeStyle = borderColor;
  ctx.lineWidth = 1.5;

  ctx.beginPath();
  ctx.roundRect(x - boxWidth / 2, y - boxHeight / 2, boxWidth, boxHeight, 5);
  ctx.fill();
  ctx.stroke();

  ctx.fillStyle = COLORS.weightText;
  ctx.textAlign = "center";
  ctx.textBaseline = "middle";
  ctx.fillText(text, x, y + 0.5);
  ctx.restore();
}

function drawEdge(edge, directed, weighted) {
  const fromNode = graph.getNodeById(edge.from);
  const toNode = graph.getNodeById(edge.to);
  if (!fromNode || !toNode) return;

  const color = COLORS.edge[edge.state] || COLORS.edge.default;
  const lineWidth = edge.state === "default" ? 2.5 : 4;

  const hasReverse =
    directed &&
    graph.edges.some((e) => e.from === edge.to && e.to === edge.from);

  ctx.save();
  ctx.strokeStyle = color;
  ctx.lineWidth = lineWidth;

  let labelX, labelY, arrowAngle;

  if (hasReverse) {
    const cp = getEdgeCurveControlPoint(fromNode, toNode);
    ctx.beginPath();
    ctx.moveTo(fromNode.x, fromNode.y);
    ctx.quadraticCurveTo(cp.x, cp.y, toNode.x, toNode.y);
    ctx.stroke();

    labelX = 0.25 * fromNode.x + 0.5 * cp.x + 0.25 * toNode.x;
    labelY = 0.25 * fromNode.y + 0.5 * cp.y + 0.25 * toNode.y;
    arrowAngle = Math.atan2(toNode.y - cp.y, toNode.x - cp.x);
  } else {
    ctx.beginPath();
    ctx.moveTo(fromNode.x, fromNode.y);
    ctx.lineTo(toNode.x, toNode.y);
    ctx.stroke();

    labelX = (fromNode.x + toNode.x) / 2;
    labelY = (fromNode.y + toNode.y) / 2;
    arrowAngle = Math.atan2(toNode.y - fromNode.y, toNode.x - fromNode.x);
  }
  ctx.restore();

  if (directed) {
    const tipX = toNode.x - Math.cos(arrowAngle) * (NODE_RADIUS + 2);
    const tipY = toNode.y - Math.sin(arrowAngle) * (NODE_RADIUS + 2);
    drawArrowhead(tipX, tipY, arrowAngle, color);
  }

  if (weighted) {
    drawWeightBadge(labelX, labelY, edge.weight, color);
  }
}

function drawPreviewEdge() {
  if (!edgeStartNode) return;

  ctx.save();
  ctx.strokeStyle = COLORS.previewLine;
  ctx.lineWidth = 2.5;
  ctx.setLineDash([6, 6]);
  ctx.beginPath();
  ctx.moveTo(edgeStartNode.x, edgeStartNode.y);
  ctx.lineTo(mousePos.x, mousePos.y);
  ctx.stroke();
  ctx.restore();
}

function drawNode(node) {
  const palette = COLORS.node[node.state] || COLORS.node.default;

  ctx.save();

  // Outer selection ring when chosen as edge source
  if (edgeStartNode && edgeStartNode.id === node.id) {
    ctx.beginPath();
    ctx.arc(node.x, node.y, NODE_RADIUS + 6, 0, Math.PI * 2);
    ctx.strokeStyle = COLORS.selectionRing;
    ctx.lineWidth = 2.5;
    ctx.setLineDash([4, 4]);
    ctx.stroke();
    ctx.setLineDash([]);
  }

  ctx.beginPath();
  ctx.arc(node.x, node.y, NODE_RADIUS, 0, Math.PI * 2);
  ctx.fillStyle = palette.fill;
  ctx.fill();
  ctx.lineWidth = 3;
  ctx.strokeStyle = palette.stroke;
  ctx.stroke();

  ctx.fillStyle = palette.text;
  ctx.font = "700 15px system-ui, sans-serif";
  ctx.textAlign = "center";
  ctx.textBaseline = "middle";
  ctx.fillText(node.label, node.x, node.y + 0.5);

  if (node.distance !== null) {
    const distText = node.distance === Infinity ? "∞" : String(node.distance);
    ctx.font = "600 11px system-ui, sans-serif";
    const badgeWidth = Math.max(24, ctx.measureText(distText).width + 10);
    const badgeX = node.x - badgeWidth / 2;
    const badgeY = node.y - NODE_RADIUS - 22;

    ctx.fillStyle = "#0f172a";
    ctx.strokeStyle = "#38bdf8";
    ctx.lineWidth = 1.5;
    ctx.beginPath();
    ctx.roundRect(badgeX, badgeY, badgeWidth, 18, 4);
    ctx.fill();
    ctx.stroke();

    ctx.fillStyle = "#38bdf8";
    ctx.fillText(distText, node.x, badgeY + 9.5);
  }
  ctx.restore();
}

function render() {
  const width = canvas.clientWidth;
  const height = canvas.clientHeight;
  ctx.clearRect(0, 0, width, height);

  for (const edge of graph.edges) {
    drawEdge(edge, isDirected, isWeighted);
  }

  drawPreviewEdge();

  for (const node of graph.nodes) {
    drawNode(node);
  }
}

// ==========================================
// Canvas Mouse & Keyboard Interactions
// ==========================================
function updateCursor(x, y) {
  if (draggingNode) {
    canvas.style.cursor = "grabbing";
    return;
  }

  const hoveredNode = getNodeAt(x, y);
  if (currentMode === "add-node") {
    canvas.style.cursor = hoveredNode ? "not-allowed" : "crosshair";
  } else if (currentMode === "move") {
    canvas.style.cursor = hoveredNode ? "grab" : "default";
  } else if (currentMode === "delete") {
    const hoveredEdge = !hoveredNode && getEdgeAt(x, y);
    canvas.style.cursor = hoveredNode || hoveredEdge ? "pointer" : "default";
  } else {
    canvas.style.cursor = hoveredNode ? "pointer" : "default";
  }
}

canvas.addEventListener("mousedown", (e) => {
  const { x, y } = getCanvasCoords(e);
  const clickedNode = getNodeAt(x, y);

  // Right-click sets End node directly in Start/End mode
  if (e.button === 2) {
    if (currentMode === "set-endpoints" && clickedNode) {
      setEndNode(clickedNode);
      render();
    }
    return;
  }

  if (e.button !== 0) return;

  if (currentMode === "add-node") {
    const tooClose = graph.nodes.some(
      (n) => Math.hypot(x - n.x, y - n.y) < NODE_RADIUS * 2.4
    );
    if (tooClose) {
      statusBar.textContent = "Too close to an existing node — click an open spot.";
      return;
    }

    const newNode = graph.addNode(x, y);
    if (startNodeId === null) {
      setStartNode(newNode);
    } else {
      statusBar.textContent = `Added node ${newNode.label}.`;
    }
    render();
    return;
  }

  if (currentMode === "add-edge") {
    if (!clickedNode) {
      edgeStartNode = null;
      statusBar.textContent = modeMessages["add-edge"];
      render();
      return;
    }

    if (!edgeStartNode) {
      edgeStartNode = clickedNode;
      statusBar.textContent = `Selected ${clickedNode.label} — now click a target node (or press Esc to cancel).`;
      render();
      return;
    }

    if (edgeStartNode.id === clickedNode.id) {
      edgeStartNode = null;
      statusBar.textContent = "Self-loops are disabled. Edge creation cancelled.";
      render();
      return;
    }

    let weight = 1;
    if (isWeighted) {
      const entered = promptForWeight(1);
      if (entered === null) {
        edgeStartNode = null;
        render();
        return;
      }
      weight = entered;
    }

    graph.addEdge(edgeStartNode.id, clickedNode.id, weight, isDirected);
    statusBar.textContent = `Connected ${edgeStartNode.label} ${isDirected ? "→" : "—"} ${clickedNode.label}${isWeighted ? ` (weight ${weight})` : ""}.`;
    edgeStartNode = null;
    render();
    return;
  }

  if (currentMode === "move") {
    if (clickedNode) {
      draggingNode = clickedNode;
      dragOffset.x = x - clickedNode.x;
      dragOffset.y = y - clickedNode.y;
      canvas.style.cursor = "grabbing";
    }
    return;
  }

  if (currentMode === "delete") {
    if (clickedNode) {
      if (clickedNode.id === startNodeId) startNodeId = null;
      if (clickedNode.id === endNodeId) endNodeId = null;
      if (edgeStartNode && edgeStartNode.id === clickedNode.id) edgeStartNode = null;

      graph.removeNode(clickedNode.id);
      statusBar.textContent = `Deleted node ${clickedNode.label} and its connected edges.`;
      render();
      return;
    }

    const clickedEdge = getEdgeAt(x, y);
    if (clickedEdge) {
      graph.removeEdge(clickedEdge.id);
      statusBar.textContent = "Deleted edge.";
      render();
    }
    return;
  }

  if (currentMode === "set-endpoints" && clickedNode) {
    if (e.shiftKey) {
      setEndNode(clickedNode);
    } else {
      setStartNode(clickedNode);
    }
    render();
  }
});

canvas.addEventListener("mousemove", (e) => {
  const { x, y } = getCanvasCoords(e);
  mousePos = { x, y };

  if (draggingNode) {
    const padX = NODE_RADIUS + 4;
    const padTop = NODE_RADIUS + 26;
    const padBottom = NODE_RADIUS + 4;

    draggingNode.x = Math.max(padX, Math.min(canvas.clientWidth - padX, x - dragOffset.x));
    draggingNode.y = Math.max(padTop, Math.min(canvas.clientHeight - padBottom, y - dragOffset.y));
    render();
    return;
  }

  if (edgeStartNode) {
    render();
  }

  updateCursor(x, y);
});

window.addEventListener("mouseup", () => {
  if (draggingNode) {
    draggingNode = null;
    canvas.style.cursor = "grab";
  }
});

canvas.addEventListener("contextmenu", (e) => {
  e.preventDefault();
});

canvas.addEventListener("dblclick", (e) => {
  if (!isWeighted) return;
  const { x, y } = getCanvasCoords(e);
  if (getNodeAt(x, y)) return;

  const clickedEdge = getEdgeAt(x, y);
  if (clickedEdge) {
    const newWeight = promptForWeight(clickedEdge.weight);
    if (newWeight !== null) {
      clickedEdge.weight = newWeight;
      statusBar.textContent = `Updated edge weight to ${newWeight}.`;
      render();
    }
  }
});

window.addEventListener("keydown", (e) => {
  if (e.key === "Escape" && edgeStartNode) {
    edgeStartNode = null;
    statusBar.textContent = "Edge creation cancelled.";
    render();
  }
});

// ==========================================
// Canvas Sizing & Toolbar Wiring
// ==========================================
function resizeCanvas() {
  const container = canvas.parentElement;
  const dpr = window.devicePixelRatio || 1;
  const width = container.clientWidth;
  const height = container.clientHeight;

  canvas.width = width * dpr;
  canvas.height = height * dpr;
  canvas.style.width = `${width}px`;
  canvas.style.height = `${height}px`;

  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  render();
}

toolButtons.forEach((btn) => {
  btn.addEventListener("click", () => {
    toolButtons.forEach((b) => b.classList.remove("active"));
    btn.classList.add("active");
    currentMode = btn.dataset.mode;
    edgeStartNode = null;
    statusBar.textContent = modeMessages[currentMode];
    render();
  });
});

directionToggle.addEventListener("click", (e) => {
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;
  directionToggle.querySelectorAll(".seg-btn").forEach((b) => b.classList.remove("active"));
  btn.classList.add("active");
  isDirected = btn.dataset.value === "directed";
  render();
});

weightToggle.addEventListener("click", (e) => {
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;
  weightToggle.querySelectorAll(".seg-btn").forEach((b) => b.classList.remove("active"));
  btn.classList.add("active");
  isWeighted = btn.dataset.value === "weighted";
  render();
});

resetVisBtn.addEventListener("click", () => {
  graph.resetVisualStates();
  statusBar.textContent = "Reset visualization states.";
  render();
});

clearBtn.addEventListener("click", () => {
  graph.clear();
  startNodeId = null;
  endNodeId = null;
  edgeStartNode = null;
  statusBar.textContent = "Canvas cleared.";
  render();
});

window.addEventListener("resize", resizeCanvas);

// ==========================================
// Initial Sample Graph
// ==========================================
function loadSampleGraph() {
  graph.clear();
  const n0 = graph.addNode(220, 180);
  const n1 = graph.addNode(420, 120);
  const n2 = graph.addNode(420, 280);
  const n3 = graph.addNode(620, 200);

  setStartNode(n0);
  setEndNode(n3);

  graph.addEdge(n0.id, n1.id, 4, true);
  graph.addEdge(n0.id, n2.id, 2, true);
  graph.addEdge(n1.id, n2.id, -1, true);
  graph.addEdge(n2.id, n1.id, 3, true);
  graph.addEdge(n1.id, n3.id, 5, true);
  graph.addEdge(n2.id, n3.id, 8, true);

  statusBar.textContent = modeMessages[currentMode];
  render();
}

resizeCanvas();
loadSampleGraph();