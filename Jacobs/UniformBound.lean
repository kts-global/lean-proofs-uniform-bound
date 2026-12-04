import Mathlib

/-!
# Jacobs.UniformBound: an abstract uniform-bound schema (no PDE content)

Credits, as instructed by Tim Jacobs (11 Nov 2026): OpenAI (the breakdown theorems), KTS Global (the C/D bridge), Terence Tao (arXiv:0710.1604: the compactness route from a qualitative statement to a quantitative bound) and Charles Fefferman (the official problem statement).
Scope of the credit: this file is purely topological and imports none of the OpenAI, KTS Global or Fefferman declarations; the idea of the schema is Tao's compactness step, stated abstractly.
Namespace Jacobs (Tim Jacobs, KTS Global). BUILDER-AUTHORED infrastructure (labelled): support, not a CHAOS-authored closing proof.

SCOPE (stated, not upgraded): this adds NO regularity. It relocates the hard content into two named hypotheses:
`hcomp` (every sublevel set of admissible data is compact in some topology) and `hloc` (local boundedness of the quantity near each datum, a stability or continuous-dependence statement).
Neither is proved here. Choice of topology and of the admissible class is the caller's, and it matters: a class that is not closed in the chosen topology cannot satisfy `hcomp`.
-/

open Set Filter Topology

namespace Jacobs

/-- A predicate that is monotone in the bound and locally bounded on a compact set is bounded on it by one constant. -/
theorem bounded_on_compact_of_locally_bounded {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (Bd : X → ℝ → Prop) (hBd : ∀ x M M', M ≤ M' → Bd x M → Bd x M')
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U ∩ K, Bd y M) :
    ∃ M : ℝ, ∀ y ∈ K, Bd y M := by
  choose U hU M hM using hloc
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hU
  refine ⟨∑ z ∈ t, |M z.1 z.2|, fun y hy => ?_⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.1 (ht hy)
  refine hBd y (M x.1 x.2) _ ?_ (hM x.1 x.2 y ⟨hyU, hy⟩)
  calc M x.1 x.2 ≤ |M x.1 x.2| := le_abs_self _
    _ ≤ ∑ z ∈ t, |M z.1 z.2| :=
      Finset.single_le_sum (f := fun z : K => |M z.1 z.2|) (fun i _ => abs_nonneg _) hxt

/-- The form `Tao.ShortBound` has: one monotone `G` with `q s ≤ G (nrm x)` for every admissible datum `x` and every solution `s` of it.
`X` = data, `P` = admissibility, `nrm` = the data norm, `Sol x s` = `s` is a solution from `x`, `q s` = the quantity bounded.
Hypotheses: every sublevel set `{x | P x ∧ nrm x ≤ a}` is compact, and near every such datum the quantity is bounded by some `M`
on the nearby admissible data of norm at most `a`. -/
theorem uniform_bound_schema {X S : Type*} [TopologicalSpace X] (P : X → Prop) (nrm : X → ℝ)
    (Sol : X → S → Prop) (q : S → ℝ)
    (hcomp : ∀ a : ℝ, IsCompact {x | P x ∧ nrm x ≤ a})
    (hloc : ∀ a : ℝ, ∀ x, P x → nrm x ≤ a → ∃ U ∈ 𝓝 x, ∃ M : ℝ,
      ∀ y ∈ U, P y → nrm y ≤ a → ∀ s, Sol y s → q s ≤ M) :
    ∃ G : ℝ → ℝ, Monotone G ∧ ∀ x, P x → ∀ s, Sol x s → q s ≤ G (nrm x) := by
  have hb : ∀ n : ℕ, ∃ M : ℝ, ∀ y ∈ {x | P x ∧ nrm x ≤ (n : ℝ)}, ∀ s, Sol y s → q s ≤ M := by
    intro n
    exact bounded_on_compact_of_locally_bounded (hcomp n) (fun y M => ∀ s, Sol y s → q s ≤ M)
      (fun y M M' h hy s hs => (hy s hs).trans h)
      (fun x hx => by
        obtain ⟨U, hU, M, hM⟩ := hloc n x hx.1 hx.2
        exact ⟨U, hU, M, fun y hy => hM y hy.1 hy.2.1 hy.2.2⟩)
  choose M hM using hb
  refine ⟨fun a => ∑ k ∈ Finset.range (⌈a⌉₊ + 1), |M k|, ?_, ?_⟩
  · intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.add_le_add_right (Nat.ceil_mono hab) 1))) (fun i _ _ => abs_nonneg _)
  · intro x hx s hs
    have hxK : x ∈ {x | P x ∧ nrm x ≤ ((⌈nrm x⌉₊ : ℕ) : ℝ)} := ⟨hx, Nat.le_ceil _⟩
    calc q s ≤ M ⌈nrm x⌉₊ := hM _ x hxK s hs
      _ ≤ |M ⌈nrm x⌉₊| := le_abs_self _
      _ ≤ ∑ k ∈ Finset.range (⌈nrm x⌉₊ + 1), |M k| :=
        Finset.single_le_sum (f := fun k => |M k|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self _))

end Jacobs
