# Prior art: formal methods in 3D graphics and visualization

December 2026

## Summary

Formal methods have reached most of the layers a 3D system stands on: exact geometry, GPU memory models, shader type systems, hybrid physics, and CAD mesh operations, some of it already in Lean 4. Scene standards are checked only for syntax and schema, by Schematron, X3DUOM, glTF-Validator and the buildingSMART service. The run-time behaviour of a 3D scene (events, routes, binding, time) has no machine-checked semantics that I could find, for X3D, VRML, glTF interactivity or USD. The method itself is not new: AWS's Cedar used a Lean model plus differential testing to find 25 bugs, and that is the precedent to cite. What x3d.ai would add is applying it to a 3D standard that several browsers implement, and carrying one model across authoring, rendering, BIM and physics. The sections below give each field's work, its technique, what it proved, and what it means for x3d.ai, ending with a gap analysis.

## 3D scene standards and runtimes

Every 3D scene standard is checked by schemas, rule sets and test assets. None has a machine-checked model of its run-time behaviour. The nearest method match is outside 3D: a formal model of DOM events, used as an oracle against web browsers.

| Work | Standard | Technique | What it checks | Formal proof? |
| --- | --- | --- | --- | --- |
| [NIST VRML Test System](https://nist.gov/itl/ssd/information-systems-group/interactive-conformance-testing-vrml) (late 1990s) | VRML97 | Flex/Bison reference parser plus a suite of test worlds, judged by people from GIF and MPEG captures | Syntax, DEF/USE names, ROUTE type matching in the parser; behaviour by eye | No. The authors say passing every test does not prove conformance |
| [X3D Schematron](https://www.web3d.org/x3d/tools/schematron/X3dSchematron.html) and the X3D Validator (Web3D, Brutzman et al.) | X3D | XPath rules run over the XML encoding | Static consistency, such as DEF before USE, interpolator key and keyValue lengths, index bounds | No. Static file checks, no run-time semantics |
| X3D Unified Object Model (X3DUOM) and DTD/XML Schema | X3D | Machine-readable node and field catalogue | Structure and field types, used to generate x3d.py, X3DJSAIL and similar | No. It is the data our Lean tables are generated from |
| [glTF-Validator](https://registry.khronos.org/glTF/specs/2.0/glTF-2.0.html) and JSON Schema (Khronos) | glTF 2.0 | Schema plus hand-written semantic checks | Accessor bounds, buffer views, structural validity | No |
| [KHR\_interactivity](https://www.khronos.org/news/press/gltf-interactivity-extension-submitted-for-ratification), submitted for ratification 16 July 2026 | glTF 2.0 | Behaviour graphs of event, flow and data nodes; sample and test assets | Conformance by test assets. The release says graphs can be constrained to prevent infinite loops | No formal semantics published |
| [AOUSD Core Specification](https://aousd.org/blog/deep-dive-aousd-core-specification-approach-and-roadmap/) for OpenUSD (roadmap Dec 2023; [Core Spec 1.0](https://digitalproduction.com/2026/01/05/aousd-releases-openusd-core-specification-1-0/) announced January 2026) | OpenUSD | Normative prose for composition and LIVRPS strength order, with Pixar's PcpMuseum test cases as reference behaviour | Composition, USDA/USDC/USDZ formats and value resolution, against conformance criteria and reference tests | No. The plan names a possible literate reference implementation, not proofs |
| [Khronos AI-powered standards](https://www.khronos.org/developers/linkto/ai-powered-standards-sigg26-slides) (SIGGRAPH 2026) | glTF and other Khronos specs | Stable IDs for each MUST/SHALL, IF/THEN predicates, AI-generated conformance tests run across vendors | Coverage of normative text by tests | No. Machine-verifiable means testable here, not proved |
| [Lerner et al., Modeling and Reasoning about DOM Events](https://cs.brown.edu/people/sk/Publications/Papers/Published/lckqk-model-reason-dom-events/), USENIX WebApps 2012 | W3C DOM (not 3D) | Executable formal model of event dispatch, used as an oracle | Real browsers; it found real errors | Executable model, tested, not proved in a theorem prover |

What stands out for x3d.ai: the DOM events paper is the closest method precedent. It is a formal event model used as a referee between browsers. Applying that idea to a 3D event model, with Lean proofs on top, has no precedent I could find.

## GPU APIs, memory models and shaders

This is the most mature formal-methods area in 3D. Concurrency on the GPU has formal models and verifiers. Shader compilers are mostly tested by fuzzing, not proved.

| Work | Target | Technique | Result |
| --- | --- | --- | --- |
| [Vulkan Memory Model](https://www.khronos.org/news/permalink/vulkan-has-just-become-the-worlds-first-graphics-api-with-a-formal-memory-model.-so-what-is-a-memory-model-and-why-should-i-care) (Khronos, Sept 2018) | Vulkan, SPIR-V, GLSL | Axiomatic memory model with an [Alloy description](https://github.com/raphlinus/Vulkan-MemoryModel) (`spirv.als`), litmus tests translated to Alloy, plus conformance tests | Khronos called it the first graphics API with a formal memory model. It is bounded model checking of litmus tests, not proofs about drivers |
| [GPUVerify](https://multicore.doc.ic.ac.uk/publications/oopsla-12.html) (Imperial and Microsoft Research, [OOPSLA 2012](https://www.doc.ic.ac.uk/~afd/papers/2012/OOPSLA.pdf)) | OpenCL and CUDA kernels | Synchronous delayed-visibility semantics; reduces kernels to a sequential program checked with Boogie; infers loop invariants | Proves race freedom and barrier-divergence freedom; evaluated on 163 kernels |
| [GraphicsFuzz / GLFuzz](https://multicore.doc.ic.ac.uk/publications/oopsla-17.html) ([OOPSLA 2017](https://www.doc.ic.ac.uk/~afd/papers/2017/OOPSLA.pdf)) | GLSL shader compilers in 17 GPU and driver configurations | Metamorphic testing: semantics-preserving shader transformations, then compare renders | More than 60 distinct bugs, including a WebGL leak that could read other tabs |
| [MC Mutants](https://users.soe.ucsc.edu/~tsorensen/publication/asplos23/) (Levine, Sorensen et al., ASPLOS 2023) | WebGPU memory model | Mutation testing of litmus-test environments, run on four GPUs | About 1,000× faster testing; two WebGPU bugs, one spec change; adopted by the WebGPU conformance suite |
| [WHLSL](https://webkit.org/blog/8482/web-high-level-shading-language/) (Apple WebKit, Nov 2018) | Proposed WebGPU shading language | Specification written in Ott, plus a reference interpreter | Claimed memory safety (bounds checks, zero init, no recursion). Superseded by WGSL; no mechanized proofs published |
| [DarthShader](https://ar5iv.labs.arxiv.org/html/2409.01824) (CISPA, CCS 2024) | WGSL translators: Tint, Naga, wgslc, DXC | IR- and AST-level fuzzing | 39 bugs, 15 CVEs |
| [LANTERN](https://arxiv.org/pdf/2609.25520) (NJIT, 2026) | WebGPU in Chromium | Mutates the official conformance suite with rules from WebIDL and from spec prose (via GPT-5, checked by hand) | Seven crashes, three reported; no formal semantics |
| [Formalizing GPU ISA in Coq](https://dl.acm.org/doi/10.1145/3299771.3299798) (ACM, 2019) | A GPU instruction set | Coq | Found in search; the page would not open, so scope is unchecked |

What stands out for x3d.ai: the GPU work stops at memory and races. Nobody proves what a scene means: what an event cascade does, which camera is bound, where a transformed point lands. That is the layer above the GPU, and it is where the X3D work sits. The Vulkan model also shows a standards body accepting a formal model as part of a spec.

## Graphics programming languages and type systems

Graphics languages catch whole classes of geometry bugs with types and verified rewrites, at compile time. None of them states what a scene does at run time.

| Work | Technique | What it guarantees |
| --- | --- | --- |
| [Gator: geometry types](https://www.cs.cornell.edu/~asampson/blog/gator.html) (Geisler, Sampson et al., [OOPSLA 2020](https://www.cs.cornell.edu/%7Edgeisler/oopsla2020.pdf)) | Types of the form `scheme<frame>.object`, such as `cart3<world>.point`, compiled to GLSL | Rejects mixing model and world space, Cartesian and homogeneous coordinates, or translating a direction as if it were a point |
| [Halide term rewriting](https://2020.splashcon.org/details/splash-2020-oopsla/42/Verifying-and-Improving-Halide-s-Term-Rewriting-System-with-Program-Synthesis) (Newcomb et al., OOPSLA 2020) | Formal proofs of the image compiler's rewrite rules, plus rule synthesis | Found and fixed 4 wrong rules and 8 that could loop forever |
| [WHLSL](https://webkit.org/blog/8482/web-high-level-shading-language/) (2018) | Ott specification, reference interpreter | Memory safety by design (listed under GPU) |

What stands out for x3d.ai: Gator is the closest match to the Transform and quaternion proofs. It checks frames by type; the Lean work proves the Transform algebra itself. The two combine: Lean proves the formulas, and geometry types stop code from mixing frames when it calls them.

## Computational geometry and topology in proof assistants

This area is deep and old. 3D geometry has been machine-checked at the scale of the Kepler conjecture. It is mathematics and algorithms, though, never a 3D standard or a renderer.

| Work | Prover | What was proved |
| --- | --- | --- |
| [Flyspeck: formal proof of the Kepler conjecture](https://ar5iv.arxiv.org/html/1501.02155) (Hales et al., 2003–2014, Forum of Mathematics Pi 2017) | HOL Light, Isabelle/HOL; main statement rechecked in HOL Zero | No packing of equal balls in 3D is denser than face-centred cubic. About 1,000 nonlinear inequalities, tame-graph enumeration and linear programs; one part takes about 5,000 CPU hours |
| [Robust geometric predicates](https://rocq-prover.org/p/rocq-robust-geometric-predicates/latest) (NetTopologySuite.Proofs, Aug 2026) | Rocq with Flocq | Shewchuk-style `orient2d` on IEEE doubles gives the exact sign of the real determinant; adaptive filter; segment intersection. It also gives counterexamples to Shewchuk's Theorem 13 as stated. 2D only |
| [Formally certified floating-point filters](https://guillaume.melquiond.fr/doc/07-tia.pdf) (Melquiond and Pion, 2007) | Coq with Gappa | Error bounds for filters in geometric predicates (record seen; full text not opened) |
| [Convex hull with hypermaps](https://dblp.uni-trier.de/rec/journals/comgeo/BrunDM12.html) (Brun, Dufourd, Magaud, Computational Geometry 2012) | Coq | An incremental convex hull algorithm over a combinatorial map (record seen) |
| [Plane Delaunay triangulation](https://www.cs.utexas.edu/~kaufmann/itp-2010/session2/bertot-ITP-10.pdf) (Dufourd and Bertot, ITP 2010) | Coq | Termination and correctness of edge flipping to a Delaunay triangulation |
| [Formalizing convex hull algorithms](https://unpaywall.org/10.1007%2F3-540-44755-5_24) (Pichardie and Bertot, TPHOLs 2001) | Coq | Knuth's orientation axioms and convex hull algorithms (record seen) |
| Mathlib | Lean 4 | Euclidean geometry, inner product spaces, quaternions and rotation groups. Our x3d-spec package uses Lean core only, not Mathlib |
| [AlphaGeometry](https://deepmind.google/blog/alphageometry-an-olympiad-level-ai-system-for-geometry/) (DeepMind, Nature, Jan 2024) | Own symbolic deduction engine, not Lean | Language model plus deduction engine solved 25 of 30 olympiad geometry problems |

What stands out for x3d.ai: the floating-point predicate work matters most in practice. Picking, collision and CSG in CAD all depend on orientation tests, and a proved `orient3d` would be a useful contribution. Nothing here touches scene graphs, events or materials.

## CAD, meshes, BIM and fabrication

The closest prior art to x3d.ai anywhere is here: a Lean 4 proof of an exact 3D mesh intersection kernel, from 2026. IFC is validated by rule engines, and CAD programs are rewritten with verified-style equalities, but no BIM schema has been put through a theorem prover.

| Work | Technique | What it covers |
| --- | --- | --- |
| [verified-3d-mesh-intersection](https://github.com/schildep/verified-3d-mesh-intersection) (2026) | Lean 4 (v4.15) | Exact CSG intersection of 3D meshes. A spec of about 93 lines says the output is the intersection of the inputs and every mesh is well formed. Over 1,000 lines of AI-written code, about 60,000 lines of proof |
| [Szalinski](https://arxiv.org/abs/1909.12252) (Nandi et al., PLDI 2020) | Equality saturation (e-graphs) with semantics-preserving CAD rewrites | Shrinks flat CSG decompiled from meshes into short programs with map and fold. Rewrites are sound by construction, not proved in a prover |
| [buildingSMART IFC Validation Service](https://validate.buildingsmart.org/) | STEP parser, EXPRESS schema, normative and industry rule sets | Checks IFC2X3, IFC4 and IFC4X3\_ADD2 files, including EXPRESS WHERE rules and functions. Rule checking, not proof |
| [Formal specification of construction requirements in EXPRESS](https://link.springer.com/article/10.1134/S036176882470018X) (Programming and Computer Software, 2024) | EXPRESS as a specification language | Requirements written as EXPRESS rules and checked on models (record seen; page would not open) |
| [IDS: Information Delivery Specification](https://www.mdpi.com/2075-5309/16/17/3404) (buildingSMART, studies to 2026) | XML requirement sets checked against IFC | Which properties and classes a model must carry. Checking, not proof |

What stands out for x3d.ai: the Lean mesh-intersection project proves that Lean can carry real 3D geometry code, with a small trusted spec and a large AI-written proof. It is a kernel in isolation. Nobody links a proved kernel to a standard's object model, a scene runtime or a knowledge graph. For IFC, the EXPRESS WHERE rules could be generated into Lean and decided, the same way the X3D field tables are.

## Physics, robotics, simulation and digital twins

Cyber-physical systems have the strongest proof tools outside mathematics: hybrid-system provers, verified ODE solvers, and numerical schemes proved down to the C code. The scene formats that carry physics, such as USD Physics, have no formal semantics and no simulator conformance suite.

| Work | Prover | What was proved |
| --- | --- | --- |
| [KeYmaera X and differential dynamic logic](https://arxiv.org/pdf/1910.11232) (Platzer, CMU) | KeYmaera X | Safety of hybrid programs, which mix discrete control and continuous dynamics. Examples: ground-robot obstacle avoidance, the ACAS X aircraft collision avoidance system, railways |
| [A Verified ODE Solver and the Lorenz Attractor](https://pmc.ncbi.nlm.nih.gov/articles/PMC6044317/) (Immler, J. Automated Reasoning 2018) | Isabelle/HOL | A rigorous ODE solver (Runge–Kutta, Poincaré maps, affine arithmetic), used to certify Tucker's computer-assisted proof of the Lorenz attractor |
| [Trusting Computations: from PDEs to actual program](https://arxiv.org/pdf/1212.6641v3.pdf) (Boldo, Clément, Filliâtre, Mayero, Melquiond, Weis; INRIA 2012) | Coq, Frama-C/Why, Gappa | A C program for the 1D wave equation: convergence under the CFL condition, round-off bounds, no run-time errors, a total error bound |
| [Robot collision detection in conformal geometric algebra](https://arxiv.org/pdf/2312.04598) (Wu et al., Capital Normal University, 2023) | HOL Light | Distance and collision conditions for balls and capsules; a two-arm industrial robot case study |
| [UsdPhysics schema](https://openusd.org/dev/api/usd_physics_page_front.html) (Pixar and NVIDIA) | None | Rigid bodies, colliders, mass precedence, joints, articulations, units. Some rules are exact, such as drive force = stiffness × (target − position) + damping × (target velocity − velocity). Others are implementation-specific. No conformance suite |
| [AOUSD Physics Working Group charter](https://project.linuxfoundation.org/hubfs/AOUSD/Charters/24.12.16%20AOUSD%20Physics%20Working%20Group%20Charter%20-%20Approved.pdf) (approved 16 Dec 2024) | None | First deliverable: a normative spec of UsdPhysics rigid bodies. Building simulators is out of scope. No conformance criteria or formal methods mentioned |

What stands out for x3d.ai: the provers exist, and the 3D formats don't use them. USD Physics has exact rules (mass precedence, drive law, units) that fit Lean as well as X3D field tables do. A Lean model of them could also referee X3D RigidBodyPhysics, which covers the same ground. Proving the simulators themselves is a different, much harder job, closer to the Immler and Boldo work.

## Rendering and materials

Rendering has strong numerical tooling, but I found no machine-checked renderer. The work clusters around floating-point accuracy and robust intersection, not proofs about what a frame should contain.

| Work | Technique | Result |
| --- | --- | --- |
| Herbie (Panchekha et al., PLDI 2015) | Samples rounding error, localises it, rewrites with a rule database and series expansions, then combines rewrites per input region | Improved every example in a numerical-methods textbook chapter, by up to 60 bits, at about 11% average overhead. Patches were accepted into a math library. It is a tool, not a proof. |
| Watertight ray/triangle intersection (Woop, Benthin, Wald, JCGT 2013) | Shears and permutes the ray into a canonical space so that the edge tests are consistent across shared edges | Guarantees no cracks between adjacent triangles under its rounding analysis. The argument is on paper, not machine-checked. |
| Robust geometric predicates (Shewchuk 1997; CGAL's exact-predicates kernel) | Adaptive-precision arithmetic with filtered exact fallback | The industry standard for robust orientation and incircle tests. Melquiond and Pion (2007, see Geometry) proved the filters correct in Coq. |
| x3d-spec BRDF module (this project) | Lean statements of energy bounds and reciprocity for the material forms X3D and glTF use | Reciprocity holds for the KHR sheen form and fails for the simplified form, matching the 2.1% defect the proof lab shows live. |
| Verified ray tracer | Searched, not found | No machine-checked ray tracer or rasteriser turned up in searches of PLDI, POPL, ITP, CPP and SIGGRAPH venues. Treat this as an absence of evidence until a proper sweep confirms it. |

**What stands out for x3d.ai.** Physically based materials are where a proof can say something a test cannot: reciprocity and energy conservation are universally quantified statements over all angles, and testing only samples them. The KHR sheen result is a concrete, publishable instance.

## Scientific and information visualization

Visualization has a verification tradition, but it borrows from numerical analysis (order-of-accuracy tests), not from proof assistants. The one formal strand is constraint solving for chart design.

| Work | Technique | Result |
| --- | --- | --- |
| Kirby and Silva, "The Need for Verifiable Visualization" (IEEE CG&A 2008) | Position paper that applies the verification and validation practice of simulation science to visualization pipelines | Argues that visualization algorithms should be tested against known convergence rates, the way solvers are. It set the agenda for the work below. |
| Etiene et al., isosurface extraction verification (IEEE TVCG 2009) | Manufactured solutions and order-of-accuracy tests on marching-cubes-style extractors | Exposed problems in two publicly available implementations that ordinary testing had missed. |
| Draco (Moritz et al., IEEE TVCG / InfoVis 2019) | Visualization design knowledge encoded as hard and soft constraints in answer-set programming (Clingo), with learned weights | Finds the best chart specification under the constraints and flags designs that break perceptual rules. It is a formal model of design, solved rather than proved. |

**What stands out for x3d.ai.** Etiene's result is the closest precedent in spirit: a mathematical oracle found bugs in shipping code. Lean adds the step this line never took, which is proving that the oracle itself matches the stated rule. For digital twins and CAD views, an isosurface or a level-of-detail switch can be checked the same way.

## VR, XR, interaction and games

Interaction is where formal work is newest and thinnest. Recent papers model interactions as graphs or Petri nets to drive automated testing. A 2025 position paper calls for making spatial interaction verifiable, but no proofs have followed yet.

| Work | Technique | Result |
| --- | --- | --- |
| Turner and Weyers, "Towards Formalisation of 3D User Interaction: Making Spatial Interaction Verifiable" (EICS Companion 2025) | Position paper on formal models for 3D interaction | Record seen, through its Crossref metadata. The ACM page would not open, so I have not read the body. |
| XRIntTest (Gu, Rojas, Shin, Sheffield; arXiv 2601.23139) | An Interaction Flow Graph, defined as a DAG over interactions, actions and conditions, a variation of extended finite state machines, built from the Unity scene | 93% interaction-flow coverage on a 456-interaction benchmark, against 8% for random. Found two unresponsive-interaction bugs caused by collider settings. |
| UltraInstinctVR (Longfils, Cauz, Blouin, Devroey; arXiv 2605.07534) | Scripted test agents, each paired with a Petri-net oracle from the Xareus scenario engine | 30 unique failures across 10 open-source projects, more than four competing tools. The oracles are models, not proved. |
| Quamara, Viganò, Schmuck, Celiktutan, "Formal methods for socio-technical security in XR" (Journal of Cybersecurity 12(1), Feb 2026) | Survey of 34 approaches across six formalisms (attack trees, timed automata, Bayesian methods, logics, UML/SysML, MDPs) | Concludes that formal methods help at design time but cannot capture human unpredictability alone, and asks for more tools and case studies. |
| KHR\_interactivity (Khronos, July 2026; see Standards) | A behaviour-graph format for glTF with a defined execution model | The first Khronos format with run-time behaviour semantics. No formal model is published with it. |

**What stands out for x3d.ai.** Every one of these defines its own interaction model per application. X3D already has one standard model, routes, events, timestamps and sensors, that is shared by every scene. That is why the cascade, binding and time proofs in the lab generalise across content in a way these per-app graphs cannot.

## The same method outside 3D

The method the proof lab uses is a small executable model in a proof assistant, proved properties, and differential testing of production code against that model. It has a proven industrial track record outside graphics, and that is the precedent to cite.

| Work | Technique | Result |
| --- | --- | --- |
| Cedar, "How We Built Cedar: A Verification-Guided Approach" (AWS et al., FSE Companion 2024) | Executable Lean models of the evaluator, authorizer and validator serve as the specification. Millions of random policies run nightly against the Rust code (cargo-fuzz, 6 hours per target). | Seven properties proved, including default deny, forbid-trumps-permit and validation soundness. Proofs found 4 validator bugs, and differential testing found 21 more. The Lean model is 1,673 lines with 5,714 lines of proof against 15,693 lines of Rust, and checks in about 3 minutes. |
| Lerner et al., DOM events oracle (USENIX WebApps 2012; see Standards) | A mechanised model of DOM event dispatch, checked against browsers | The closest precedent for X3D events: a model of a browser event spec, tested against real browsers, which its authors report found real errors in browsers. |
| x3d-spec and the proof lab (this project) | The Cedar pattern applied to X3D: Lean model, 57 theorems, a live oracle against X\_ITE | Found an X\_ITE fan-out double send (4.4.8.3), a bind-stack divergence (7.2.2, shortest counterexample of three steps), whole-cycle fraction 0, and three schema type mismatches. |

**What stands out for x3d.ai.** Cedar shows the cost is modest: a model about a tenth the size of the production code, a proof-to-model ratio near 3.4 to 1, and most of the bugs coming from differential testing rather than the proofs. That is the budget to propose for each layer of the framework.

## Gap analysis

Put together, the prior art covers the parts of a 3D system below and beside the scene, and leaves the scene's behaviour almost untouched.

| Layer | What has been machine-checked | What has not |
| --- | --- | --- |
| Arithmetic and geometry | Robust predicates, convex hulls, combinatorial maps, Flyspeck, mesh intersection in Lean 4 | Most renderer-side geometry: culling, LOD, picking |
| GPU and shaders | Vulkan's memory model (Alloy), race freedom (GPUVerify), typed shader languages (Gator, WHLSL) | Pipeline state, image layouts and synchronisation as a whole |
| Physics and motion | Hybrid systems (KeYmaera X), ODE solvers (Isabelle), wave-equation numerics (Coq) | Any game or scene physics engine; UsdPhysics has no formal semantics |
| Scene formats | Schemas and syntax: X3D Schematron, X3DUOM, glTF-Validator, buildingSMART checks, IDS | **Run-time behaviour**: events, routes, binding, time, sensors. Nothing machine-checked for X3D, VRML, glTF interactivity or USD. |
| Interaction and XR | Per-application test models (IFGs, Petri nets), security models at design time | A shared, standard interaction model with proved properties |
| Materials | Numerical tooling (Herbie), paper derivations | Proved reciprocity and energy bounds for the standard BRDFs |

**Where x3d.ai is new.** On this evidence, three things are unclaimed. First, a machine-checked semantics of a 3D scene standard's run-time behaviour, which is the event cascade, bind stack and TimeSensor. Second, differential testing of independent browsers against that semantics, which has found real divergences. Third, one model that spans authoring (MCP and Blender), several renderers, BIM and physics. No prior work crosses those layers.

**Limits of this survey.** Searches covered PLDI, POPL, OOPSLA, ITP, CPP, SIGGRAPH, Web3D, TVCG and arXiv through December 2026, but some publisher pages would not open, and those rows are marked. Before claiming "first" in a paper, run a structured search of the ACM Digital Library and IEEE Xplore for Web3D, Eurographics and VRST, and ask the Web3D Consortium's members directly.
