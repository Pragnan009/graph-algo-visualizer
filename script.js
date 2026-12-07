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
const speedSlider = document.getElementById("speed-slider");
const runBtn = document.getElementById("run-btn");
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

const EDGE_Z_ORDER = {
  default: 0,
  rejected: 1,
  relaxed: 2,
  active: 3,
  mst: 4,
  path: 5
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

// Animation Engine State
let isRunning = false;
let activeRunId = 0;

const modeMessages = {
  "add-node": "Mode: Add Node — Click empty space to place a node. Double-click any edge to edit its weight.",
  "add-edge": "Mode: Add Edge — Click a source node, then a target node. Press Esc to cancel.",
  move: "Mode: Move — Drag any node to reposition it.",
  delete: "Mode: Delete — Click any node or edge to remove it.",
  "set-endpoints": "Mode: Start / End — Left-click for Start (green), Right-click or Shift+Click for End (red, click again to clear)."
};

// ==========================================
// Supporting Data Structures (MinHeap & DSU)
// ==========================================
class MinHeap {
  constructor(compareFn = (a, b) => a.key - b.key) {
    this.heap = [];
    this.compare = compareFn;
  }

  size() {
    return this.heap.length;
  }

  isEmpty() {
    return this.heap.length === 0;
  }

  push(item) {
    this.heap.push(item);
    this._bubbleUp(this.heap.length - 1);
  }

  pop() {
    if (this.heap.length === 0) return null;
    const top = this.heap[0];
    const last = this.heap.pop();
    if (this.heap.length > 0) {
      this.heap[0] = last;
      this._bubbleDown(0);
    }
    return top;
  }

  _bubbleUp(index) {
    while (index > 0) {
      const parent = Math.floor((index - 1) / 2);
      if (this.compare(this.heap[index], this.heap[parent]) >= 0) break;
      [this.heap[index], this.heap[parent]] = [this.heap[parent], this.heap[index]];
      index = parent;
    }
  }

  _bubbleDown(index) {
    const length = this.heap.length;
    while (true) {
      let smallest = index;
      const left = 2 * index + 1;
      const right = 2 * index + 2;

      if (left < length && this.compare(this.heap[left], this.heap[smallest]) < 0) {
        smallest = left;
      }
      if (right < length && this.compare(this.heap[right], this.heap[smallest]) < 0) {
        smallest = right;
      }
      if (smallest === index) break;
      [this.heap[index], this.heap[smallest]] = [this.heap[smallest], this.heap[index]];
      index = smallest;
    }
  }
}

class DisjointSet {
  constructor(ids) {
    this.parent = new Map();
    this.rank = new Map();
    for (const id of ids) {
      this.parent.set(id, id);
      this.rank.set(id, 0);
    }
  }

  find(x) {
    if (this.parent.get(x) !== x) {
      this.parent.set(x, this.find(this.parent.get(x)));
    }
    return this.parent.get(x);
  }

  union(a, b) {
    const rootA = this.find(a);
    const rootB = this.find(b);
    if (rootA === rootB) return false;

    const rankA = this.rank.get(rootA);
    const rankB = this.rank.get(rootB);

    if (rankA < rankB) {
      this.parent.set(rootA, rootB);
    } else if (rankA > rankB) {
      this.parent.set(rootB, rootA);
    } else {
      this.parent.set(rootB, rootA);
      this.rank.set(rootA, rankA + 1);
    }
    return true;
  }
}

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
      return { edge: duplicate, updated: true };
    }

    const edge = {
      id: this.nextEdgeId++,
      from: fromId,
      to: toId,
      weight,
      state: "default"
    };
    this.edges.push(edge);
    return { edge, updated: false };
  }

  removeDuplicateUndirectedEdges() {
    const seen = new Set();
    let removedCount = 0;

    this.edges = this.edges.filter((edge) => {
      const a = Math.min(edge.from, edge.to);
      const b = Math.max(edge.from, edge.to);
      const key = `${a}-${b}`;
      if (seen.has(key)) {
        removedCount++;
        return false;
      }
      seen.add(key);
      return true;
    });

    return removedCount;
  }

  getNodeById(id) {
    return this.nodes.find((n) => n.id === id);
  }

  getEdgeById(id) {
    return this.edges.find((e) => e.id === id);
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

function hasParallelEdge(edge) {
  return (
    isDirected &&
    graph.edges.some(
      (e) => e.id !== edge.id && e.from === edge.to && e.to === edge.from
    )
  );
}

function getEdgeAt(x, y, threshold = 10) {
  for (let i = graph.edges.length - 1; i >= 0; i--) {
    const edge = graph.edges[i];
    const fromNode = graph.getNodeById(edge.from);
    const toNode = graph.getNodeById(edge.to);
    if (!fromNode || !toNode) continue;

    let distance;
    if (hasParallelEdge(edge)) {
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
  if (endNodeId === node.id) {
    endNodeId = null;
  }
  startNodeId = node.id;
  graph.resetVisualStates();
  statusBar.textContent = `Start node set to ${node.label}.`;
}

function toggleEndNode(node) {
  if (endNodeId === node.id) {
    endNodeId = null;
    graph.resetVisualStates();
    statusBar.textContent = `Cleared End node. Algorithms will explore the full graph from Start.`;
    return;
  }
  if (startNodeId === node.id) {
    startNodeId = null;
  }
  endNodeId = node.id;
  graph.resetVisualStates();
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
  const isCurved = hasParallelEdge(edge);

  ctx.save();
  ctx.strokeStyle = color;
  ctx.lineWidth = lineWidth;

  let labelX, labelY, arrowAngle;

  if (isCurved) {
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

  const orderedEdges = [...graph.edges].sort(
    (a, b) => (EDGE_Z_ORDER[a.state] || 0) - (EDGE_Z_ORDER[b.state] || 0)
  );

  for (const edge of orderedEdges) {
    drawEdge(edge, isDirected, isWeighted);
  }

  drawPreviewEdge();

  for (const node of graph.nodes) {
    drawNode(node);
  }
}

// ==========================================
// Async Animation Engine
// ==========================================
class RunCancelledError extends Error {
  constructor() {
    super("Animation cancelled");
    this.name = "RunCancelledError";
  }
}

function getDelayMs() {
  return 1050 - Number(speedSlider.value);
}

function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

async function step(runId, message, delayFactor = 1) {
  if (runId !== activeRunId) throw new RunCancelledError();
  if (message) statusBar.textContent = message;
  render();
  await sleep(Math.max(20, getDelayMs() * delayFactor));
  if (runId !== activeRunId) throw new RunCancelledError();
}

function setNodeVisual(node, state, preserveStart = true, preserveEnd = true) {
  if (!node) return;
  if (preserveStart && node.id === startNodeId) return;
  if (preserveEnd && node.id === endNodeId) return;
  node.state = state;
}

function setControlsLocked(locked) {
  isRunning = locked;
  toolButtons.forEach((btn) => (btn.disabled = locked));
  directionToggle.querySelectorAll(".seg-btn").forEach((btn) => (btn.disabled = locked));
  weightToggle.querySelectorAll(".seg-btn").forEach((btn) => (btn.disabled = locked));
  algorithmSelect.disabled = locked;

  if (locked) {
    runBtn.textContent = "Stop";
    runBtn.classList.remove("primary-btn");
    runBtn.classList.add("stop-btn");
    edgeStartNode = null;
    draggingNode = null;
  } else {
    runBtn.textContent = "Run";
    runBtn.classList.remove("stop-btn");
    runBtn.classList.add("primary-btn");
  }
}

function cancelActiveRun(message) {
  activeRunId++;
  if (isRunning) {
    setControlsLocked(false);
    if (message) statusBar.textContent = message;
  }
}

async function highlightPath(runId, parentNode, parentEdge, targetId) {
  const pathNodes = [];
  const pathEdges = [];
  let curr = targetId;

  while (curr !== undefined && curr !== null) {
    pathNodes.push(curr);
    if (parentEdge.has(curr)) {
      pathEdges.push(parentEdge.get(curr));
    }
    curr = parentNode.get(curr);
  }

  pathNodes.reverse();
  pathEdges.reverse();

  for (let i = 0; i < pathNodes.length; i++) {
    const node = graph.getNodeById(pathNodes[i]);
    setNodeVisual(node, "path", true, true);
    if (i < pathEdges.length) {
      const edge = graph.getEdgeById(pathEdges[i]);
      if (edge) edge.state = "path";
    }
    await step(
      runId,
      `Tracing path: ${pathNodes.map((id) => graph.getNodeById(id)?.label).join(" → ")}`,
      0.5
    );
  }

  return pathNodes.map((id) => graph.getNodeById(id)?.label).join(" → ");
}

// ==========================================
// Algorithms
// ==========================================

// 1. Breadth-First Search (BFS)
async function runBFS(runId, startId) {
  const adj = graph.getAdjacencyList(isDirected, isWeighted);
  const visited = new Set([startId]);
  const parentNode = new Map();
  const parentEdge = new Map();
  const queue = [startId];
  const order = [];

  await step(
    runId,
    `BFS: Starting at ${graph.getNodeById(startId).label}. Queue: [${graph.getNodeById(startId).label}]`
  );

  while (queue.length > 0) {
    const u = queue.shift();
    const uNode = graph.getNodeById(u);
    order.push(uNode.label);

    setNodeVisual(uNode, "visiting");
    await step(
      runId,
      `BFS: Visiting ${uNode.label}. Queue: [${queue.map((id) => graph.getNodeById(id).label).join(", ")}]`
    );

    if (endNodeId !== null && u === endNodeId) {
      const pathStr = await highlightPath(runId, parentNode, parentEdge, endNodeId);
      statusBar.textContent = `BFS complete! Target ${uNode.label} found. Shortest hop path: ${pathStr}`;
      render();
      return;
    }

    for (const { to: v, edgeId } of adj.get(u)) {
      const edge = graph.getEdgeById(edgeId);
      const vNode = graph.getNodeById(v);

      if (!visited.has(v)) {
        visited.add(v);
        parentNode.set(v, u);
        parentEdge.set(v, edgeId);
        queue.push(v);

        if (edge) edge.state = "active";
        setNodeVisual(vNode, "visiting");
        await step(runId, `BFS: Discovered ${vNode.label} from ${uNode.label}.`, 0.75);
        if (edge) edge.state = "relaxed";
      }
    }

    setNodeVisual(uNode, "visited");
  }

  if (endNodeId !== null) {
    statusBar.textContent = `BFS complete. Target ${graph.getNodeById(endNodeId).label} is unreachable from ${graph.getNodeById(startId).label}.`;
  } else {
    statusBar.textContent = `BFS complete! Traversal order: ${order.join(" → ")}`;
  }
  render();
}

// 2. Depth-First Search (DFS)
async function runDFS(runId, startId) {
  const adj = graph.getAdjacencyList(isDirected, isWeighted);
  const visited = new Set();
  const parentNode = new Map();
  const parentEdge = new Map();
  const order = [];
  let foundTarget = false;

  async function dfsVisit(u) {
    if (foundTarget) return;
    visited.add(u);
    const uNode = graph.getNodeById(u);
    order.push(uNode.label);

    setNodeVisual(uNode, "visiting");
    await step(runId, `DFS: Exploring ${uNode.label}. Visited order: ${order.join(" → ")}`);

    if (endNodeId !== null && u === endNodeId) {
      foundTarget = true;
      return;
    }

    for (const { to: v, edgeId } of adj.get(u)) {
      if (foundTarget) return;
      if (!visited.has(v)) {
        const edge = graph.getEdgeById(edgeId);
        parentNode.set(v, u);
        parentEdge.set(v, edgeId);

        if (edge) edge.state = "active";
        await step(runId, `DFS: Traversing edge ${uNode.label} → ${graph.getNodeById(v).label}.`, 0.7);
        if (edge) edge.state = "relaxed";

        await dfsVisit(v);
      }
    }

    setNodeVisual(uNode, "visited");
  }

  await dfsVisit(startId);

  if (foundTarget) {
    const pathStr = await highlightPath(runId, parentNode, parentEdge, endNodeId);
    statusBar.textContent = `DFS complete! Target ${graph.getNodeById(endNodeId).label} found. Path: ${pathStr}`;
  } else if (endNodeId !== null) {
    statusBar.textContent = `DFS complete. Target ${graph.getNodeById(endNodeId).label} is unreachable.`;
  } else {
    statusBar.textContent = `DFS complete! Traversal order: ${order.join(" → ")}`;
  }
  render();
}

// 3. Dijkstra's Shortest Path
async function runDijkstra(runId, startId) {
  if (isWeighted && graph.edges.some((e) => e.weight < 0)) {
    statusBar.textContent = "Dijkstra's requires non-negative edge weights. Use Bellman-Ford for negative weights.";
    return;
  }

  const adj = graph.getAdjacencyList(isDirected, isWeighted);
  const dist = new Map();
  const parentNode = new Map();
  const parentEdge = new Map();
  const settled = new Set();
  const pq = new MinHeap();

  for (const node of graph.nodes) {
    dist.set(node.id, Infinity);
    node.distance = Infinity;
  }

  dist.set(startId, 0);
  graph.getNodeById(startId).distance = 0;
  pq.push({ key: 0, nodeId: startId });

  await step(runId, `Dijkstra: Initialized distances. Start ${graph.getNodeById(startId).label} = 0.`);

  while (!pq.isEmpty()) {
    const { key: d, nodeId: u } = pq.pop();
    if (settled.has(u) || d > dist.get(u)) continue;

    settled.add(u);
    const uNode = graph.getNodeById(u);
    setNodeVisual(uNode, "visiting");
    await step(runId, `Dijkstra: Popped ${uNode.label} (dist = ${d}). Checking outgoing edges...`);

    if (endNodeId !== null && u === endNodeId) {
      const pathStr = await highlightPath(runId, parentNode, parentEdge, endNodeId);
      statusBar.textContent = `Dijkstra complete! Shortest path to ${uNode.label}: ${pathStr} (cost = ${d}).`;
      render();
      return;
    }

    for (const { to: v, weight, edgeId } of adj.get(u)) {
      if (settled.has(v)) continue;

      const edge = graph.getEdgeById(edgeId);
      const vNode = graph.getNodeById(v);
      const prevEdgeState = edge ? edge.state : "default";

      if (edge) edge.state = "active";
      await step(
        runId,
        `Dijkstra: Checking ${uNode.label} → ${vNode.label} (${d} + ${weight} vs ${dist.get(v) === Infinity ? "∞" : dist.get(v)}).`,
        0.7
      );

      const candidate = d + weight;
      if (candidate < dist.get(v)) {
        dist.set(v, candidate);
        vNode.distance = candidate;
        parentNode.set(v, u);
        parentEdge.set(v, edgeId);
        pq.push({ key: candidate, nodeId: v });

        if (edge) edge.state = "relaxed";
        setNodeVisual(vNode, "visiting");
        await step(runId, `Dijkstra: Relaxed ${vNode.label} → new dist = ${candidate}.`, 0.7);
      } else if (edge) {
        edge.state = prevEdgeState;
      }
    }

    setNodeVisual(uNode, "visited");
  }

  if (endNodeId !== null) {
    const targetDist = dist.get(endNodeId);
    if (targetDist < Infinity) {
      const pathStr = await highlightPath(runId, parentNode, parentEdge, endNodeId);
      statusBar.textContent = `Dijkstra complete! Shortest path: ${pathStr} (cost = ${targetDist}).`;
    } else {
      statusBar.textContent = `Dijkstra complete. Target ${graph.getNodeById(endNodeId).label} is unreachable.`;
    }
  } else {
    statusBar.textContent = `Dijkstra complete! Shortest distances computed from ${graph.getNodeById(startId).label}.`;
  }
  render();
}

// 4. Bellman-Ford Shortest Path
async function runBellmanFord(runId, startId) {
  const dist = new Map();
  const parentNode = new Map();
  const parentEdge = new Map();

  for (const node of graph.nodes) {
    dist.set(node.id, Infinity);
    node.distance = Infinity;
  }

  dist.set(startId, 0);
  graph.getNodeById(startId).distance = 0;

  const relaxEdges = [];
  for (const edge of graph.edges) {
    const weight = isWeighted ? edge.weight : 1;
    relaxEdges.push({ from: edge.from, to: edge.to, weight, edgeId: edge.id });
    if (!isDirected) {
      relaxEdges.push({ from: edge.to, to: edge.from, weight, edgeId: edge.id });
    }
  }

  const V = graph.nodes.length;
  await step(runId, `Bellman-Ford: Running up to ${V - 1} relaxation pass(es) over ${relaxEdges.length} directed edge(s).`);

  for (let pass = 1; pass <= V - 1; pass++) {
    let updated = false;

    for (const item of relaxEdges) {
      const uDist = dist.get(item.from);
      if (uDist === Infinity) continue;

      const uNode = graph.getNodeById(item.from);
      const vNode = graph.getNodeById(item.to);
      const edge = graph.getEdgeById(item.edgeId);
      const prevEdgeState = edge ? edge.state : "default";

      if (edge) edge.state = "active";
      await step(
        runId,
        `Bellman-Ford (Pass ${pass}/${V - 1}): Testing ${uNode.label} → ${vNode.label} (w = ${item.weight}).`,
        0.55
      );

      const candidate = uDist + item.weight;
      if (candidate < dist.get(item.to)) {
        dist.set(item.to, candidate);
        vNode.distance = candidate;
        parentNode.set(item.to, item.from);
        parentEdge.set(item.to, item.edgeId);
        updated = true;

        if (edge) edge.state = "relaxed";
        setNodeVisual(vNode, "visited");
        await step(
          runId,
          `Bellman-Ford (Pass ${pass}/${V - 1}): Relaxed ${vNode.label} to ${candidate}.`,
          0.6
        );
      } else if (edge) {
        edge.state = prevEdgeState;
      }
    }

    if (!updated) {
      await step(runId, `Bellman-Ford: Converged early on pass ${pass} (no distances changed).`, 0.8);
      break;
    }
  }

  // V-th pass: highlight all edges still relaxable (negative-weight cycle)
  const negCycleEdges = [];
  for (const item of relaxEdges) {
    const uDist = dist.get(item.from);
    if (uDist !== Infinity && uDist + item.weight < dist.get(item.to)) {
      const edge = graph.getEdgeById(item.edgeId);
      if (edge) edge.state = "rejected";
      negCycleEdges.push(`${graph.getNodeById(item.from).label}→${graph.getNodeById(item.to).label}`);
    }
  }

  if (negCycleEdges.length > 0) {
    statusBar.textContent = `Bellman-Ford: Negative-weight cycle detected (${negCycleEdges.join(", ")})! Shortest paths are undefined.`;
    render();
    return;
  }

  if (endNodeId !== null) {
    const targetDist = dist.get(endNodeId);
    if (targetDist < Infinity) {
      const pathStr = await highlightPath(runId, parentNode, parentEdge, endNodeId);
      statusBar.textContent = `Bellman-Ford complete! Shortest path: ${pathStr} (cost = ${targetDist}).`;
    } else {
      statusBar.textContent = `Bellman-Ford complete. Target ${graph.getNodeById(endNodeId).label} is unreachable.`;
    }
  } else {
    statusBar.textContent = `Bellman-Ford complete! Shortest distances computed from ${graph.getNodeById(startId).label}.`;
  }
  render();
}

// 5. Prim's Minimum Spanning Tree
async function runPrim(runId, startId) {
  if (isDirected) {
    statusBar.textContent = "Prim's MST requires an Undirected graph. Switch the toggle to Undirected and run again.";
    return;
  }

  if (endNodeId !== null) {
    const endNode = graph.getNodeById(endNodeId);
    if (endNode) endNode.state = "default";
  }

  const adj = graph.getAdjacencyList(false, isWeighted);
  const inMST = new Set();
  const pq = new MinHeap();
  let totalWeight = 0;
  let edgesUsed = 0;

  pq.push({ key: 0, nodeId: startId, edgeId: null });
  await step(runId, `Prim's MST: Growing tree from ${graph.getNodeById(startId).label}.`);

  while (!pq.isEmpty()) {
    const { key: weight, nodeId: u, edgeId } = pq.pop();
    const uNode = graph.getNodeById(u);
    const edge = edgeId !== null ? graph.getEdgeById(edgeId) : null;

    if (inMST.has(u)) {
      if (edge && edge.state !== "mst") {
        edge.state = "rejected";
        await step(runId, `Prim's MST: Skipping edge to ${uNode.label} (already in MST, would form a cycle).`, 0.55);
      }
      continue;
    }

    inMST.add(u);
    setNodeVisual(uNode, "visiting", true, false);

    if (edge) {
      edge.state = "mst";
      totalWeight += weight;
      edgesUsed++;
      await step(runId, `Prim's MST: Added ${uNode.label} via edge (weight = ${weight}). Total MST weight = ${totalWeight}.`);
    } else {
      await step(runId, `Prim's MST: Seeded MST with start node ${uNode.label}.`);
    }

    setNodeVisual(uNode, "visited", true, false);

    for (const neighbor of adj.get(u)) {
      if (!inMST.has(neighbor.to)) {
        const candidateEdge = graph.getEdgeById(neighbor.edgeId);
        if (candidateEdge && candidateEdge.state === "default") {
          candidateEdge.state = "active";
        }
        pq.push({ key: neighbor.weight, nodeId: neighbor.to, edgeId: neighbor.edgeId });
      }
    }
    render();
  }

  const note =
    inMST.size < graph.nodes.length
      ? ` (Graph is disconnected: covered ${inMST.size}/${graph.nodes.length} nodes.)`
      : "";
  statusBar.textContent = `Prim's MST complete! ${edgesUsed} edge(s), total weight = ${totalWeight}.${note}`;
  render();
}

// 6. Kruskal's Minimum Spanning Tree
async function runKruskal(runId) {
  if (isDirected) {
    statusBar.textContent = "Kruskal's MST requires an Undirected graph. Switch the toggle to Undirected and run again.";
    return;
  }

  for (const node of graph.nodes) {
    node.state = "default";
  }

  const dsu = new DisjointSet(graph.nodes.map((n) => n.id));
  const sortedEdges = [...graph.edges].sort((a, b) => {
    const wa = isWeighted ? a.weight : 1;
    const wb = isWeighted ? b.weight : 1;
    return wa - wb;
  });

  let totalWeight = 0;
  let edgesUsed = 0;
  const maxEdges = Math.max(0, graph.nodes.length - 1);

  await step(runId, `Kruskal's MST: Sorted ${sortedEdges.length} edge(s) by ascending weight.`);

  for (const edge of sortedEdges) {
    if (edgesUsed === maxEdges) break;

    const uNode = graph.getNodeById(edge.from);
    const vNode = graph.getNodeById(edge.to);
    const weight = isWeighted ? edge.weight : 1;

    edge.state = "active";
    await step(runId, `Kruskal's MST: Testing edge ${uNode.label} — ${vNode.label} (weight = ${weight}).`, 0.75);

    if (dsu.union(edge.from, edge.to)) {
      edge.state = "mst";
      setNodeVisual(uNode, "visited", false, false);
      setNodeVisual(vNode, "visited", false, false);
      totalWeight += weight;
      edgesUsed++;
      await step(runId, `Kruskal's MST: Accepted ${uNode.label} — ${vNode.label}. Total MST weight = ${totalWeight}.`);
    } else {
      edge.state = "rejected";
      await step(runId, `Kruskal's MST: Rejected ${uNode.label} — ${vNode.label} (creates a cycle).`, 0.65);
    }
  }

  const note =
    edgesUsed < maxEdges
      ? ` (Graph is disconnected: built a Minimum Spanning Forest with ${edgesUsed} edge(s).)`
      : "";
  statusBar.textContent = `Kruskal's MST complete! ${edgesUsed} edge(s), total weight = ${totalWeight}.${note}`;
  render();
}

// ==========================================
// Algorithm Dispatcher
// ==========================================
async function startVisualization() {
  if (graph.nodes.length === 0) {
    statusBar.textContent = "Add at least one node before running an algorithm.";
    return;
  }

  const algo = algorithmSelect.value;

  if (algo !== "kruskal" && startNodeId === null) {
    setStartNode(graph.nodes[0]);
  }

  graph.resetVisualStates();
  render();

  const runId = ++activeRunId;
  setControlsLocked(true);

  try {
    switch (algo) {
      case "bfs":
        await runBFS(runId, startNodeId);
        break;
      case "dfs":
        await runDFS(runId, startNodeId);
        break;
      case "dijkstra":
        await runDijkstra(runId, startNodeId);
        break;
      case "bellman-ford":
        await runBellmanFord(runId, startNodeId);
        break;
      case "prim":
        await runPrim(runId, startNodeId);
        break;
      case "kruskal":
        await runKruskal(runId);
        break;
    }
  } catch (err) {
    if (!(err instanceof RunCancelledError)) {
      console.error(err);
      statusBar.textContent = "An unexpected error occurred during visualization.";
    }
  } finally {
    if (runId === activeRunId) {
      setControlsLocked(false);
    }
  }
}

// ==========================================
// Canvas Mouse & Keyboard Interactions
// ==========================================
function updateCursor(x, y) {
  if (isRunning) {
    canvas.style.cursor = "default";
    return;
  }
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
  if (isRunning) return;

  const { x, y } = getCanvasCoords(e);
  const clickedNode = getNodeAt(x, y);

  if (e.button === 2) {
    if (currentMode === "set-endpoints" && clickedNode) {
      toggleEndNode(clickedNode);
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

    graph.resetVisualStates();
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

    graph.resetVisualStates();
    const result = graph.addEdge(edgeStartNode.id, clickedNode.id, weight, isDirected);
    const arrow = isDirected ? "→" : "—";
    const weightText = isWeighted ? ` (weight ${weight})` : "";
    statusBar.textContent = result.updated
      ? `Updated edge ${edgeStartNode.label} ${arrow} ${clickedNode.label}${weightText}.`
      : `Connected ${edgeStartNode.label} ${arrow} ${clickedNode.label}${weightText}.`;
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
      graph.resetVisualStates();
      statusBar.textContent = `Deleted node ${clickedNode.label} and its connected edges.`;
      render();
      return;
    }

    const clickedEdge = getEdgeAt(x, y);
    if (clickedEdge) {
      graph.removeEdge(clickedEdge.id);
      graph.resetVisualStates();
      statusBar.textContent = "Deleted edge.";
      render();
    }
    return;
  }

  if (currentMode === "set-endpoints" && clickedNode) {
    if (e.shiftKey) {
      toggleEndNode(clickedNode);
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
    updateCursor(mousePos.x, mousePos.y);
  }
});

canvas.addEventListener("contextmenu", (e) => {
  e.preventDefault();
});

canvas.addEventListener("dblclick", (e) => {
  if (isRunning || !isWeighted) return;
  const { x, y } = getCanvasCoords(e);
  if (getNodeAt(x, y)) return;

  const clickedEdge = getEdgeAt(x, y);
  if (clickedEdge) {
    const newWeight = promptForWeight(clickedEdge.weight);
    if (newWeight !== null) {
      clickedEdge.weight = newWeight;
      graph.resetVisualStates();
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
    if (isRunning) return;
    toolButtons.forEach((b) => b.classList.remove("active"));
    btn.classList.add("active");
    currentMode = btn.dataset.mode;
    edgeStartNode = null;
    statusBar.textContent = modeMessages[currentMode];
    render();
  });
});

directionToggle.addEventListener("click", (e) => {
  if (isRunning) return;
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;

  const nextDirected = btn.dataset.value === "directed";
  if (nextDirected === isDirected) return;

  directionToggle.querySelectorAll(".seg-btn").forEach((b) => b.classList.remove("active"));
  btn.classList.add("active");
  isDirected = nextDirected;
  edgeStartNode = null;
  graph.resetVisualStates();

  if (!isDirected) {
    const removed = graph.removeDuplicateUndirectedEdges();
    statusBar.textContent =
      removed > 0
        ? `Switched to Undirected mode (merged ${removed} opposing edge pair${removed > 1 ? "s" : ""}).`
        : "Switched to Undirected mode.";
  } else {
    statusBar.textContent = "Switched to Directed mode.";
  }
  render();
});

weightToggle.addEventListener("click", (e) => {
  if (isRunning) return;
  const btn = e.target.closest(".seg-btn");
  if (!btn) return;

  const nextWeighted = btn.dataset.value === "weighted";
  if (nextWeighted === isWeighted) return;

  weightToggle.querySelectorAll(".seg-btn").forEach((b) => b.classList.remove("active"));
  btn.classList.add("active");
  isWeighted = nextWeighted;
  graph.resetVisualStates();
  statusBar.textContent = isWeighted ? "Switched to Weighted mode." : "Switched to Unweighted mode.";
  render();
});

runBtn.addEventListener("click", () => {
  if (isRunning) {
    cancelActiveRun("Visualization stopped.");
  } else {
    startVisualization();
  }
});

resetVisBtn.addEventListener("click", () => {
  cancelActiveRun();
  graph.resetVisualStates();
  statusBar.textContent = "Reset visualization states.";
  render();
});

clearBtn.addEventListener("click", () => {
  cancelActiveRun();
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
  toggleEndNode(n3);

  graph.addEdge(n0.id, n1.id, 4, true);
  graph.addEdge(n0.id, n2.id, 2, true);
  graph.addEdge(n2.id, n1.id, 5, true);
  graph.addEdge(n1.id, n2.id, -3, true);
  graph.addEdge(n1.id, n3.id, 5, true);
  graph.addEdge(n2.id, n3.id, 6, true);

  statusBar.textContent = modeMessages[currentMode];
  render();
}

resizeCanvas();
loadSampleGraph();