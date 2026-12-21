import SectionPrograms

/-!
# The section program on finite blocks

Finite coordinate sets I and J can in particular be Fin m and Fin n.
A free coordinate has weight b = q/a. A prescribed coordinate has weight
one on the required letter and zero elsewhere. Scores sum over all words,
with test values zero on words using a letter of weight greater than one.

The zero-one event is given by its indicator. Only the normalized face
inequalities are required as input in integral_feasible. The tensor identity
uses the actual feasible optimum, including when a block has value zero.
The lower rounding estimate and the asymptotic results are paper proofs.
-/

#check SectionPrograms.weight
#check SectionPrograms.Budget
#check SectionPrograms.value
#check SectionPrograms.integral_feasible
#check SectionPrograms.integral_score_le
#check SectionPrograms.value_attained
#check SectionPrograms.split_weight
#check SectionPrograms.slice_feasible
#check SectionPrograms.average_budget
#check SectionPrograms.value_tensor
