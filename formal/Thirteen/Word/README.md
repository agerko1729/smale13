# Scalar motions for sampled sums of products

The theorem [Thirteen.realize_word](Main.lean) gives a sequence of
regular scalar motions whose displacement at specified real labels
keeps the alternating signs of a sum of products of exponential sums.
Its stage bound is $3kt\,8^m$. The supplementary
[Thirteen.realize_word_both](Costs.lean) improves the bound to
$$
                  \min(3kt\,4^m,\ 24kt\,m^3).
$$
The definitions of the sampled expression and regular flight are in
[Basic](../Basic.lean). No restriction on the size of the exponents
or constant coefficients is needed.

This formalization uses the method of the
[scalar reduction in Section 5](../../../paper/smale13.tex).
Only values at finitely many labels are required. The target elementary
map is an exact local exponential flow, approximated after choosing the
small parameter. The product step uses the difference of two brackets
to cancel all derivatives exactly. In the formal proof only
values, with strict sign margins, are passed to the next stage.

## Ingredients

1. [Symbolic](Symbolic.lean) gives a class of local families closed
   under composition and exact division of a parameter difference.
   The resulting label-shift rule gives the needed first coefficient,
   even for shifts of arbitrarily high order.
2. [Approx](Approx.lean) gives a composition rule for simultaneous
   approximation on finite sets. [Pair](Pair.lean) treats reversible
   local families, addition and Lie brackets.
3. [Curve](Curve.lean) explicitly solves the elementary compression
   motion by inverting $v\exp(v)$ on the positive ray.
   [Compression](Compression.lean) changes a normalized coordinate
   that tends continuously to $\exp(-bx)$. An intermediate-value
   argument gives the desired approximations at positive scales.
4. [Elementary](Elementary.lean) builds the exact target exponential
   motion and its inverse as approximable local families.
   [Algebra](Algebra.lean) combines their first coefficients.
5. [Main](Main.lean) retains the signs by a single choice of parameter
   and common approximation for all the labels. [Costs](Costs.lean)
   also balances the product tree.

See the [rebuild instructions](../../README.md) for the complete project.

These theorems alone assert no existence of planar cycles.
