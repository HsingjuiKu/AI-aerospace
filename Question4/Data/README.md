# Observation data

The release uses integer summaries from the HippaLove Team replication archive. All indices start at zero, excluding the header. Times are in seconds. Station and target names, absolute timestamps and original observation identifiers are absent.

## Intervals and flow

`intervals.csv` contains 11,443 observations in the archived row order. A row describes a single observation. Its weight is 2, 3 or 5. The exposure duration lies in [120, 240]. The left and right slacks measure the time between the observation and the two ends of its assigned window. Each successor index points to the next row along one station or target chain. The gap runs from the current finish to the successor start. A pair of −1 values ends a chain.

The program checks the 10 station chains and 4,848 target chains against a shared set of relative start times. An observation with two routes to the same successor must produce the same time along both routes. Positive durations and gaps preclude a consistent directed cycle.

For row `i` the start node is `2*i`, the end node is `2*i+1` and the common anchor is `2*n`. An edge `u → v` bounds the shift difference `delta[u] - delta[v]`. Edge IDs follow six consecutive blocks. Within each block rows occur in increasing order, omitting absent successors.

| Block | Direction | Slack in seconds | Count |
| --- | --- | --- | ---: |
| Window opens | anchor to start | left | 11,443 |
| Window closes | end to anchor | right | 11,443 |
| Minimum duration | start to end | duration − 120 | 11,443 |
| Maximum duration | end to start | 240 − duration | 11,443 |
| Station order | end to next start | station gap − 30 | 11,433 |
| Revisit order | end to next start | target gap − 172,800 | 6,595 |

`flow.csv` is a sparse integer witness obtained by solving the tight graph from `intervals.csv`. It gives the constraint ID and a positive multiplier. An omitted ID has multiplier zero. A different maximum flow may have a different support. The Lean implementation checks the supplied witness and separately solves the network using only the observations and tight arcs.

## Aggregate tables

- `windows.csv` tabulates the number of candidate windows and the number of targets whose longest window has each duration. Duration zero includes targets with no eligible window.
- `capacity.csv` lists the lengths of 75 station availability intervals before and after removing 30 seconds on each side. The program checks the recorded endpoint case and evaluates the linear erosion model at intermediate margins.
- `buckets.csv` groups 30-second buckets by price, available seconds and occupied seconds. Frequency is the multiplicity. Prices are scaled by 100,000. Occupancy can include station transition time, so its sum differs from the sum of exposure durations.
- `Observation/Bounds.lean` stores the archived scaled certificate total 1,266,715,281,220. Multiplying a competition score by 300 and then by 100,000 puts it in the same units.

## Provenance

SHA-256 digests of the source summaries in the replication archive follow.

```text
9fa851257c063245a4e0681874678eb4b141c11bd7dc6a8f2ded9efe747196e0  intervals.csv
6d9bf6621c7f554b0aa7b8804ebd9ceb6afc9444074d0830e19aab58687158e1  window_counts.npz
49f7e45c487b25c0a20a4d1f73f117f50ad2613b1063732a4a933734f22dcf12  price_histogram.npz
```

The CSVs contain all numerical inputs required by this package. The binary archives are unnecessary for the replay.
