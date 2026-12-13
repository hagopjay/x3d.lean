# A research paper: yes

*From the proof lab's Findings tab. The counts are as they stood when the lab was built (57 theorems); the package now has 72, with x3d_mcp's scene editor added (`X3DSpec/MCP/SceneOps.lean`), a third implementation with real findings.*

There is a paper here, and the lab is its artefact. The new part isn't "Lean proves a theorem about graphics". It's a working loop: a proved model of a 3D standard's run-time semantics, plus schemas generated from the standard, used as a referee between independent browsers. It has found bugs in two of them.

Proved semantics as a test oracle for X3D: machine-checked event cascades, binding stacks and field types, with differential testing of browsers

## Abstract

X3D defines run-time behaviour in prose: ROUTE cascades, binding stacks, time-dependent nodes. Its browsers implement that prose independently and disagree in ways no schema validator can see. We formalise the core of ISO/IEC 19775-1 in Lean 4 and prove 57 theorems: cascade termination and reachability, binding-stack event laws, TimeSensor fraction laws, the factored Transform, quaternion composition and BRDF reciprocity. We generate field tables from the standard's object model and from a browser's sources, and decide their differences in the Lean kernel. We then use the proved definitions as an oracle against implementations. The oracle found a binding-stack defect in a Rust/WebGPU browser (632 of 5,000 cases, fixed), three event-model deviations in X_ITE (binding stack, events per field per timestamp, loop cutting), six field-type disagreements, and a non-reciprocal sheen form in common use.

## Contributions

- A Lean 4 model of X3D event cascades, bindable stacks and TimeSensor timing, with proofs that hold for every firing order the spec allows.
- Schema facts decided over generated tables: 266 standard nodes and 299 X_ITE nodes, six exact disagreements, ROUTE-table soundness for x3d.wgpu.
- A differential oracle and its results on two browsers, with a fix and regression tests for one.
- Proofs for the Transform factorisation and BRDF reciprocity, including an exact defect formula for one-direction sheen scaling.
- A loom graph that links each theorem to spec clauses, nodes, fields, code and tests.
- This lab, as an executable artefact: monitors derived from the theorems, live against a real browser, with mutants that measure what each monitor kills.
## Research questions

- Can a proved model of a 3D standard's semantics find real defects in mature implementations? (So far: yes, in two.)
- Where the standard is silent, such as fan-in order or the loop rule, can proofs tell harmless freedom from behaviour content authors can see?
- What does formalisation cost, in proof lines and hours per clause, and which clauses repay it?
## Evaluation plan

- Run the oracle against X_ITE, X3DOM, FreeWRL, Castle Game Engine and x3d.wgpu; report every disagreement and whether each maintainer confirmed it.
- Mutation score: the mutants in this lab and more, per monitor. Which theorems kill which faults? The binding lab already shows one that only replay catches.
- Proof effort per clause, build time (about 18 s clean), and how stable the proofs stay as Lean and the spec change.
## Threats to validity

- Model fidelity: the Lean model is our reading of the prose. Disagreements need a check against the spec text, as done here for three of six.
- This page checks the theorems' statements with JavaScript transcriptions of the Lean definitions, not with Lean itself. The package's own oracle runs the Lean code.
- X_ITE is observed through its scripting interface, at one version, in one browser engine.
## Before submitting

Report the X_ITE binding and event-count issues upstream and ask the X3D working group about the loop rule. Confirm the three open schema disagreements. Extend the oracle to a second JavaScript browser. Likely homes: the ACM Web3D symposium for the X3D audience, or a formal-methods venue such as CPP or ITP for the proof side.

