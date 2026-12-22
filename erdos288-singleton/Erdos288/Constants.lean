import Erdos288.BinomialBounds

namespace Erdos288.SingletonForm
open Real

theorem weight0 : exp (-((2563:ℝ)/10000)) + exp (-((14877:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight1 : exp (-((22022:ℝ)/10000)) + exp (-((1174:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight2 : exp (-((5552:ℝ)/10000)) + exp (-((8537:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight3 : exp (-((2039:ℝ)/10000)) + exp (-((16911:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight4 : exp (-((16538:ℝ)/10000)) + exp (-((2125:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem weight5 : exp (-((1615:ℝ)/10000)) + exp (-((19037:ℝ)/10000)) ≤ 1 := by
  apply exp_pair <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap0 : exp ((16134:ℝ)/100000) ≤ 1175104/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap1 : exp ((190340:ℝ)/100000) ≤ 6708685/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap2 : exp ((20360:ℝ)/100000) ≤ 1225827/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap3 : exp ((169050:ℝ)/100000) ≤ 5422211/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap4 : exp ((165350:ℝ)/100000) ≤ 5225256/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

theorem cap5 : exp ((21230:ℝ)/100000) ≤ 1236538/1000000 := by
  apply exp_cap <;> norm_num [Finset.sum_range_succ, Nat.factorial]

end Erdos288.SingletonForm
