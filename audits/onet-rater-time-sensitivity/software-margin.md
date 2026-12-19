# A six-percentage-point certificate for software developers

The O*NET Software Developers record (15-1252.00) gives a concrete lower bound on the magnitude of the change in rater disagreement when equal task weights are replaced by estimated task times. At any within-occupation distortion ratio up to two, the time-weighted human E1 share minus the time-weighted GPT-4 E1 share is **more than six percentage points lower** than the same difference with equal weights. The shares measure task classifications. Time is estimated, and the calculation concerns the specified model for uncertainty.

**Certificate from the archived enumeration.** Orient the contrast so its baseline is positive. Let L be the smallest oriented baseline contrast across label completions and R the first ratio at which any completion can reach zero. For 1 ≤ Γ < R and finite R, the oriented contrast obeys

    corrected contrast ≥ (L/Γ) × (R−Γ)/(R−1).

Indeed, for any completion, let P and N be positive and absolute negative time masses centered at the unweighted label mean and T total uncorrected time. Then (P−N)/T ≥ L and P/N ≥ R whenever N > 0. The numerator after correction is at least P−ΓN. Since N ≤ (P−N)/(R−1), this numerator is at least (P−N)(R−Γ)/(R−1), which is positive. The corrected time denominator is at most ΓT. The same inequalities hold for N=0. This certificate can be conservative.

For software developers use the negative orientation. In the archived tables, L = 2109567432905532661/11900000000000001071 > 17/100 and R = 2683031682091410240/573464249185877579 > 9/2. With Γ=2 the ratio (R−2)/(R−1) exceeds 5/7. Hence the magnitude exceeds (17/200)(5/7)=17/280 > 6/100. This uses rational inequalities on the archived output and does not depend on running the new marginal-envelope script.

For lawyers (23-1011.00), even the direction can change within the same error model. The archived strictly positive baseline has breakdown radius 8767118092508757/8051751534998053, strictly between one and two. A limiting completion attains zero at that radius and permits a negative contrast at Γ=2. These two examples show why the sign count alone cannot describe occupation-level sensitivity.

[Archived baseline intervals](linkage.json) · [Archived sharp sign radii](sensitivity.json) · [Software Developers, O*NET](https://www.onetonline.org/link/summary/15-1252.00) · [Lawyers, O*NET](https://www.onetonline.org/link/summary/23-1011.00)
