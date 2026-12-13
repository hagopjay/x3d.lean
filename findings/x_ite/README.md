# X_ITE 16.9.1 against X3DSpec

Open `poc/proof-lab/index.html` (it loads X_ITE 16.9.1 from jsDelivr). Each tab runs a scene in
X_ITE and checks the result against the theorems listed beside it.

## 1. Two events from one field in one timestamp (4.4.8.3)

Cascade tab: pick the "Loop with exits" graph and "X_ITE 16.9.1, live", then press Run cascade. `fired_le_routes` turns red:
node 4 gets two events through ROUTE 3→4, so node 3's field emitted twice in one timestamp.
4.4.8.3: "Nodes that contain output events shall produce at most one event per field per
timestamp." `terminal_fired_iff` shows a gap: ROUTE 2→0 has a reachable source and never fires.
On "Diamond" every check holds.

## 2. set_bind FALSE below the top is ignored (7.2.2)

Binding tab: pick "X_ITE 16.9.1, live" and press Search every sequence up to 5 steps. 489 of 37,448 disagree
with the model. The shortest, which Replay shortest counterexample runs live: bind V1, unbind V0, unbind V1. 7.2.2 says a
set_bind FALSE removes the node from the stack wherever it is; X_ITE's `BindableStack.update`
only pops it when it is on top, so V0 comes back when the standard has it gone.

## 3. fraction_changed 0 at a whole cycle (8.4.1)

Time tab: tick loop, pick "X_ITE TimeSensor, live" and press Start. `frac_pos` flags a fraction of exactly 0 after
the start. At a cycle end X_ITE's `set_prepare` sends the last value (1) and then the wrapped
fraction (0) in the same frame; 8.4.1 has fraction 1 at whole cycles.

## 4. Three field types (X3DUOM)

Schema tab, Try all 80 pairs live: 80 of 80 live addRoute results match X_ITE's own table, and 8 of
them disagree with the standard, all on `particleLifetime` and `loopStart`. Route
`TimeSensor.cycleTime` to `ParticleSystem.particleLifetime`: X_ITE accepts it, and the lifetime
becomes the current time in seconds, about 57 years.
