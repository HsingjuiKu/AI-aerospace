# AI + Aerospace

[Read the technical report](HippaLove-Feasible-Geometry-EN.pdf) · [Quick start](#quick-start) · [How to cite](#how-to-cite) · [HippaLove Research](https://hippaloveai.com/research)

**Can a telescope spend 88 more seconds on one target without losing a single point across the network?** Yes. One visit can grow from 124 to 212 seconds if the neighboring visits move with it.

**HippaLove Team** placed first in both Question 1 and Question 4 of the Baidu Famou AI + Aerospace Competition. We built two independent Lean 4 projects to explore what can still change in a launch trajectory or a telescope schedule once it meets its constraints.

![Of 561 sampled ascent designs, 248 meet all checked limits. Observation 4782 starts 38 seconds earlier and ends 50 seconds later at the same network score.](overview.svg)

## Explore the results

### Question 1 · Orbital ascent

Our simulated vehicle delivered **10,664.52 kg** to orbit, 29.82% above the reference payload. The code explores small changes around that trajectory.

A small change in one flight parameter can alter the altitude, speed and angle at which a vehicle reaches orbit. To keep those quantities on target, several parameters have to change together.

In our local model, 15 independent equations tie together 29 design variables. Nearby solutions form a curved surface called a *manifold*. There are **14 independent directions** along that surface, and 13 preserve payload to first order. The grid above shows a two-dimensional slice. Each cell represents one trial, with closer sampling in some regions than others.

Accounting for curvature reduced the root-mean-square error in predicted payload change from **26.50 g to 0.72 g** across all 561 trials.

[Follow the derivation](Question1/README.md) · [Inspect the samples](Question1/Data/README.md) · [See the run output](Question1/RESULTS.md)

### Question 4 · Optical observation scheduling

The schedule covers 11,443 visits to 4,848 targets across 10 stations. For the chosen visits, windows and order, the maximum score is **40,029.73 points** rounded to two decimals. Of those visits, 7,195 can individually change length while the network keeps that score.

To give visit 4782 another 88 seconds, the solver takes time from two visits that earn the same number of points per second. The four visits between 4782 and 4356 start 50 seconds later and keep their original lengths.

| Visit ID | Original duration | New duration | Change |
| --- | ---: | ---: | ---: |
| 8802 | 158 s | 120 s | −38 s |
| **4782** | **124 s** | **212 s** | **+88 s** |
| 4356 | 209 s | 159 s | −50 s |

The three visits still add up to 491 seconds. The program checks the complete schedule against all 63,800 timing constraints and verifies the score using exact integer arithmetic.

[Follow the proof](Question4/README.md) · [Inspect the schedule data](Question4/Data/README.md) · [See the run output](Question4/RESULTS.md)

## Quick start

[Install Lean with Lake](https://lean-lang.org/install/). Both projects specify Lean 4.24.0 and use only its bundled standard library. Open a terminal in the repository root and run either example.

**Reproduce the telescope example**

```sh
cd Question4
lake build
lake exe question4 --maximize 4782 longest.csv
lake env lean Tests.lean
cd ..
```

Look for `Row 4782 reaches 212 s` and `PASS | Question 4`. The file `Question4/longest.csv` records the shifts for every visit. IDs start at zero. Choose a fresh filename on each run.

**Reproduce the ascent analysis**

```sh
cd Question1
lake build
lake exe question1
lake env lean Tests.lean
cd ..
```

Look for `rank 15 | tangent 14 | regular payload level 13` and `PASS | Question 1`.

Lean is both a programming language and a proof assistant. The build checks the mathematical proofs. The programs then run on the supplied data. Question 1 combines exact algebra with floating-point calculations for curvature and orbital motion. Question 4 constructs an optimality certificate for the fixed schedule order. The [51-page report](HippaLove-Feasible-Geometry-EN.pdf) covers the full competition approach. The code here starts from the archived trajectory and the selected visits.

## How to cite

For the **methods and results**, cite the report.

> HippaLove Team (2026, December). *Feasible Geometry in Orbital Ascent and Optical Observation Scheduling* (Technical report). HippaLove Research.

For the **code and experiments**, cite the software version you used.

> HippaLove Team (2026). *AI + Aerospace* (Version 0.1.0) [Computer software].

[Download both BibTeX entries](CITATION.bib) · [View citation metadata](CITATION.cff)

<details>
<summary>Copy BibTeX</summary>

```bibtex
@techreport{hippalove2026geometry,
  author      = {{HippaLove Team}},
  title       = {{Feasible Geometry in Orbital Ascent and Optical Observation Scheduling}},
  institution = {HippaLove Research},
  type        = {Technical Report},
  year        = {2026},
  month       = dec
}

@misc{hippalove2026aerospace,
  author       = {{HippaLove Team}},
  title        = {{AI + Aerospace}},
  year         = {2026},
  howpublished = {Computer software},
  version      = {0.1.0},
  note         = {Version 0.1.0, Lean 4.24.0}
}
```

</details>

## Contributing

For a reproducible issue, include the question number, your `lean --version` output, the command you ran and the result you expected. For a change to a calculation or proof, please include a small test case.

## License

The original code and documentation are available under the [MIT License](LICENSE).
