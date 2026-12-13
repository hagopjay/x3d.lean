# Lean × X3D proof lab

One page, six labs. Each lab runs a live X3D scene in X_ITE 16.9.1 beside the Lean theorems that
say what the scene must do, and checks the scene against them as you change it. Break the
implementation on purpose (each lab has mutants), watch the theorem that catches it turn red, then
heal it.

Open `index.html` in a browser; X_ITE loads from jsDelivr. Rebuild after editing `src/` with
`python3 -I build.py`.

| Lab | Theorems from `X3DSpec` | What the live X_ITE run showed |
|---|---|---|
| Cascade | `fired_le_routes`, `terminal_events_eq_reach`, `terminal_fired_iff`, `fan_in_order_dependent` | On a loop with exits, node 3's field sent two events in one timestamp (against 4.4.8.3), and ROUTE 2→0 never fired. 300 of 300 random schedules match Reach. |
| Binding | `setBind_events`, `boundEvents_spec`, `setBind_false_below`, `replay_nodup` | 489 of 37,448 set_bind sequences disagree with 7.2.2. The shortest is three steps: bind V1, unbind V0, unbind V1. X_ITE's BindableStack only pops a FALSE that is on top. |
| Time | `frac_le_one`, `frac_eq_one_iff`, `frac_periodic`, `elapsed_*` | When looping, X_ITE sends fraction 0 at a whole cycle where 8.4.1 gives 1. |
| Transform | `code_eq_spec`, `rot_mul`, `norm2_mul`, `dist2_scale` | The factored matrix equals the seven-factor product to rounding; the `nocenter` and `unnorm` mutants fail by the predicted \|q\|⁴ error. |
| BRDF | `withSheen_defect`, `baseCoat_reciprocal`, `withSheenKHR_reciprocal` | The one-direction sheen form is 2.1% non-reciprocal, and the Lean formula predicts the defect to 1.8e-16. The KHR min form is reciprocal. |
| Schema | `encodings_disagree_exactly`, `rust_route_table_sound`, `bindables_have_interface` | 80 of 80 live addRoute results match X_ITE's own table; 8 of them disagree with the standard, all on `particleLifetime` and `loopStart`. |

The Findings tab has the paper outline.

## Test

`tests/smoke.sh` builds the page, serves it with a local X_ITE from npm, and opens every lab in
headless Chromium. `tests/drive.js` takes a JSON list of steps (`click`, `check`, `select`,
`fill`, `eval`, `wait`, `dump`, `shot`) for anything more; set `PLAYWRIGHT` and `CHROME` if
playwright-core or Chromium are not where Node finds them.
