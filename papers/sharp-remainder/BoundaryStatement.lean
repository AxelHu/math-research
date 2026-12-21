import SharpRemainder.GapExit
import SharpRemainder.KnotBound
import SharpRemainder.MomentTransfer
import SharpRemainder.PhaseChoice

/-! Statements for the supplement on one and two leaders. -/

open SharpRemainder.MomentTransfer

#print moment
#print ratio
#print cost
#check pair_gap
#check transfer_mass_lt

open SharpRemainder.GapExit

#print SharpRemainder.GapExit.Update
#print SharpRemainder.GapExit.Travel
#check one_step
#check Travel.sum_before_exit
#check Travel.mass_budget
#check Travel.first_exit
#check Travel.terminal_rate
#check Travel.no_exit
#check strong_model

open SharpRemainder.KnotBound

#print SharpRemainder.KnotBound.H
#print SharpRemainder.KnotBound.m
#print SharpRemainder.KnotBound.g
#print SharpRemainder.KnotBound.D
#print SharpRemainder.KnotBound.slope

#check left_endpoint
#check difference
#check secant
#check slope_drop
#check secants_strict
#check chord_lower
#check above_chord
#check above_min
#check endpoint_test
#check reciprocal_bound

open SharpRemainder.PhaseChoice

#print line
#print crossing
#print SharpRemainder.PhaseChoice.Data
#check interior
#check order
#check SharpRemainder.PhaseChoice.Data.high_gap
#check SharpRemainder.PhaseChoice.Data.low_gap
#check SharpRemainder.PhaseChoice.Data.switches
#check extra_switch
