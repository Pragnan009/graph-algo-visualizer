# Graph Algorithm Visualizer

An interactive graph algorithm visualizer built with vanilla HTML, CSS, and JavaScript. Create nodes and edges directly on a canvas, switch between directed and undirected graphs, add weights, choose a start and end point, and watch algorithms run step by step.

## Features

- Add, move, connect, and delete nodes and edges
- Switch between **Directed** and **Undirected** graphs
- Switch between **Weighted** and **Unweighted** graphs
- Set start and target nodes
- Adjust visualization speed
- Pause a running visualization by using the **Stop** button
- Reset visualization colors or clear the entire graph
- Edit edge weights by double-clicking an edge
- Support for negative edge weights
- Render opposing directed edges as curved parallel edges

## Algorithms

### Traversal

- **Breadth-First Search (BFS)** — explores neighbors level by level
- **Depth-First Search (DFS)** — explores branches recursively

### Shortest Path

- **Dijkstra's Algorithm** — calculates shortest paths with non-negative weights
- **Bellman-Ford** — supports negative weights and detects negative-weight cycles

### Minimum Spanning Tree

- **Prim's Algorithm** — grows a minimum spanning tree from a starting node
- **Kruskal's Algorithm** — adds edges in ascending weight order using a disjoint-set structure

## Getting Started

There is no package installation or build step.

### Run locally

```bash
git clone https://github.com/Pragnan009/graph-algo-visualizer.git
cd graph-algo-visualizer
python3 -m http.server 8000
```

Open <http://localhost:8000> in your browser.

You can also open `index.html` directly in a modern browser.

## How to Use

1. The **Add Node** tool creates nodes by clicking empty areas of the canvas.
2. Use **Add Edge** to select a source node and then a target node.
3. Weighted edges prompt for a numeric weight when created.
4. Double-click an edge to edit its weight.
5. Use **Move** to reposition nodes.
6. Use **Delete** to remove nodes or edges.
7. Use **Start / End** to choose algorithm endpoints:
   - Left-click a node to set the start node
   - Right-click or Shift-click a node to set the end node
8. Select an algorithm and click **Run**.
9. Use the speed slider to control the animation pace.

## Controls

| Control | Action |
|---|---|
| Add Node | Creates a node in an open area |
| Add Edge | Creates or updates an edge between two nodes |
| Move | Drags a node to a new position |
| Delete | Removes a node or edge |
| Start / End | Sets the start and target nodes |
| Directed / Undirected | Changes graph direction behavior |
| Weighted / Unweighted | Enables or disables edge weights |
| Run / Stop | Starts or cancels the current visualization |
| Reset Path | Clears algorithm visualization states |
| Clear | Removes every node and edge |

## Visualization Colors

| Color | Meaning |
|---|---|
| Green | Start node or accepted MST edge |
| Red | Target node, rejected edge, or cycle edge |
| Amber | Currently active or visiting node/edge |
| Blue | Visited node or relaxed edge |
| Purple | Final highlighted path |

## Project Structure

```text
.
├── index.html  # Page structure and application controls
├── style.css   # Layout, toolbar, canvas, and visualization styling
└── script.js   # Graph model, rendering, interactions, and algorithms
```

## Implementation Notes

- `Graph` stores nodes and edges and provides adjacency-list generation.
- `MinHeap` supports Dijkstra's algorithm and Prim's algorithm.
- `DisjointSet` tracks connected components for Kruskal's algorithm.
- The async `step()` function updates the canvas and status bar before waiting for the configured animation delay.
- `RunCancelledError` prevents canceled animations from continuing.
- The application loads a sample directed, weighted graph at startup.

## Browser Support

Use a modern browser with support for:

- HTML Canvas
- JavaScript `async`/`await`
- `CanvasRenderingContext2D.roundRect()`

## License

No license has been specified for this repository.
