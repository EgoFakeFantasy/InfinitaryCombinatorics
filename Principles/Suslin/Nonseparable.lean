import LineCCC

/-! A condition deciding every member of a family of cuts leaves an
open interval disjoint from that family. This uses both completeness and
density of the full chain, even when one of the two families is empty. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate Decides[M] / decides_m (Q S A p) in M :=
  ⟪p ∈ A ∨ Avoid(Q, S, A, p)⟫
end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


variable (O : Cond_order_d M Q S Q) (atom : Atomless M Q S)
variable (c : CutLine M Q S D X L)

include c C O atom in
theorem CutLine.misses (sub : Inc M U X) (hx : M.mem x Q)
    (dec : ∀ a, M.mem a U → Decides M Q S a x) : ¬ OrderDense M X L U := by
  intro dense
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  let φ : UnarySchema 1 := { code := closedₛ .mem (.bound 1) .newest }
  let ψ : UnarySchema 1 := { code := closedₛ .neg (.mem (.bound 1) .newest) }
  obtain ⟨V, hv⟩ := ZF.separation_exists_d Z φ ρ U
  obtain ⟨W, hw⟩ := ZF.separation_exists_d Z ψ ρ U
  have right a : M.mem a V ↔ M.mem a U ∧ M.mem x a := by
    rw [hv a]
    simp only [schema_read, φ, Formula.satisfies_mem_iff]
    rfl
  have left a : M.mem a W ↔ M.mem a U ∧ ¬ M.mem x a := by
    rw [hw a]
    simp only [schema_read, ψ, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨A, ha, upper, _, av⟩ := c.toCutChain.join C O (U := W)
    (fun a h => c.chain (sub a ((left a).mp h).1))
  obtain_dep ⟨B, hb, lower, all⟩ := c.toCutChain.meet C (U := V)
    (fun b h => c.chain (sub b ((right b).mp h).1))
  have xb := all x hx (fun b h => ((right b).mp h).2)
  have xa : ¬ M.mem x A := by
    refine av x hx ?_ x hx (O.refl x hx)
    intro a h
    obtain ⟨au, n⟩ := (left a).mp h
    exact (dec a au).resolve_left n
  have n : ¬ Inc M B A := fun ba => xa (ba x xb)
  have ab : Strict M A B := ⟨(c.comp A ha B hb).resolve_right n, n⟩
  obtain_dep ⟨l, hl, al, lb⟩ := c.middle C O atom ha hb ab
  obtain_dep ⟨r, hr, lr, rb⟩ := c.middle C O atom (c.chain hl) hb lb
  obtain_dep ⟨t, ht, lt, tr⟩ := dense l hl r hr ((c.edge l r).mpr ⟨hl, hr, lr⟩)
  by_cases xt : M.mem x t
  · exact ((c.lt tr).trans rb).2 (lower t ((right t).mpr ⟨ht, xt⟩))
  · exact (al.trans (c.lt lt)).2 (upper t ((left t).mpr ⟨ht, xt⟩))

end InfinitaryCombinatorics.Suslin
