import Nonseparable
import Branch

/-! Every regular open cut is decided above a bounded height: bound
an internal maximal antichain of deciding nodes. Regularity of omega-one
then supplies a simultaneous decision for any countable family. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})
set_predicate Settled[M] / settled_m (P R H Q S A i) in M :=
  ⟪∀ t ∈ Q, Reaches_d(P, R, H, i, t) → Decides(Q, S, A, t)⟫
end

structure TreeCone (M : Structure.{u}) (κ P R H Q S : M.Domain) : Prop where
  tree : Tree_d M κ P R H
  order : Cond_order_d M Q S Q
  inh : ∃ p, M.mem p Q
  sub : Inc M Q P
  edge : ∀ x y, Entry_d M x y S ↔ M.mem x Q ∧ M.mem y Q ∧ Entry_d M x y R
  reaches : ∀ x, M.mem x Q → ∀ i, M.mem i κ →
    ∃ t, Below_d M Q S Q t x ∧ Reaches_d M P R H i t

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


variable (hw : M.IsOmega ω) (hk : M.IsHartogsNumber I κ ω)
variable (g : TreeCone M κ P R H Q S) (cc : Ccc_d M I ω Q S Q)

include C hw hk g cc in
theorem TreeCone.settled (reg : RegularCut M Q S A) :
    ∃ i, M.mem i κ ∧ Settled M P R H Q S A i := by
  let ρ : Env M 3 := ⟨fun i => [Q,S,A].get i, fun _ => Q⟩
  let φ : UnarySchema 3 := {
    code := closedₛ decides_m (.bound 1) (.bound 2) (.bound 3) .newest }
  obtain ⟨W, mem⟩ := ZF.separation_exists_d Z φ ρ Q
  have mw t : M.mem t W ↔ M.mem t Q ∧ Decides M Q S A t :=
    (mem t).trans (and_congr_right fun _ => readₛ decides_sat_l M C.1 ..)
  obtain_dep ⟨B, bw, anti, maximal⟩ := antichain_subset_l C g.order W
  let σ : Env M 1 := ⟨fun _ => H, fun _ => H⟩
  let ψ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have height a i : ψ.denote σ a i ↔ Entry_d M a i H := readₛ entry_sat_l M C.1 ..
  have total a (ha : M.mem a B) : ∃ i, M.mem i κ ∧ ψ.denote σ a i :=
    (g.tree.2.2.2.1 a (g.sub a (anti.1 a ha).1)).imp fun i h => ⟨h.1, (height a i).mpr h.2⟩
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C ψ σ total
  obtain ⟨d, hd⟩ := ZF.exists_identityBijection Z I ω
  have wc := ZF.omega_cardinal_l I Z hw
  have wk := (hk.2 ω wc.1).mpr ⟨d, hd.1⟩
  have regular := ZFC.hartogs_regular_l I C hw ⟨wc, d, hd.1⟩ hk
  obtain_dep ⟨i, hi, range⟩ := ZF.ord_range_bound_l I Z regular wk (cc B anti) fn
  refine ⟨i, hi, fun t ht hit => ?_⟩
  obtain_dep ⟨y, hy, yi, ty⟩ := hit
  by_cases ta : M.mem t A
  · exact Or.inl ta
  obtain_dep ⟨s, hs, st, miss⟩ := reg.2.2 t ht ta
  obtain_dep ⟨a, ha, u, us, ua⟩ :=
    maximal s ((mw s).mpr ⟨hs, Or.inr miss⟩) hs (ne_of_mem C hs)
  have aq := (anti.1 a ha).1
  have ap := g.sub a aq
  have tp := g.sub t ht
  have up := g.sub u us.1
  have ut := g.order.trans u s t us.1 hs ht us.2.2 st
  have below : Entry_d M t a S := by
    rcases g.tree.2.1 t a tp ap ⟨u, ⟨up, ne_of_mem C up, ((g.edge u t).mp ut).2.2⟩,
        ((g.edge u a).mp ua).2.2⟩ with h | h
    · exact (g.edge t a).mpr ⟨ht, aq, h⟩
    have ay := g.tree.1.trans a t y ap tp hy h ty
    obtain_dep ⟨j, ji, aj⟩ := range.2.2 a ha
    have hj := hk.1.transitive i hi j ji
    rcases g.tree.2.2.2.2.2 a ap y hy j hj i hi ay ((height a j).mp (spec a j aj)) yi
        with ij | ⟨_, eq⟩
    · exact False.elim (KP.mem_irrefl_d K i ((hk.1.mem hi).transitive j ji i ij))
    · exact False.elim (ne_of_mem C ji eq)
  rcases ((mw a).mp (bw a ha)).2 with aa | av
  · exact Or.inl (reg.2.1 a aa t ht below)
  · exact Or.inr (fun z hz zt => av z hz (g.order.trans z t a hz ht aq zt below))

include C hw hk g cc in
theorem TreeCone.decideAll (small : M.CardinalLessOrEqual I U ω)
    (cuts : ∀ a, M.mem a U → RegularCut M Q S a) :
    ∃ t, M.mem t Q ∧ ∀ a, M.mem a U → Decides M Q S a t := by
  let ρ : Env M 5 := ⟨fun i => [P,R,H,Q,S].get i, fun _ => P⟩
  let φ : BinarySchema 5 := {
    code := closedₛ settled_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  have sat a i : φ.denote ρ a i ↔ Settled M P R H Q S a i := readₛ settled_sat_l M C.1 ..
  have total a (ha : M.mem a U) : ∃ i, M.mem i κ ∧ φ.denote ρ a i :=
    (g.settled C hw hk cc (cuts a ha)).imp fun i h => ⟨h.1, (sat a i).mpr h.2⟩
  obtain_dep ⟨f, fn, spec⟩ := ZFC.uniformize_formula_l I C φ ρ total
  obtain ⟨d, hd⟩ := ZF.exists_identityBijection Z I ω
  have wc := ZF.omega_cardinal_l I Z hw
  have wk := (hk.2 ω wc.1).mpr ⟨d, hd.1⟩
  have regular := ZFC.hartogs_regular_l I C hw ⟨wc, d, hd.1⟩ hk
  obtain_dep ⟨b, hb, range⟩ := ZF.ord_range_bound_l I Z regular wk small fn
  obtain ⟨p, hp⟩ := g.inh
  obtain_dep ⟨t, ht, y, hy, yb, ty⟩ := g.reaches p hp b hb
  refine ⟨t, ht.1, fun a ha => ?_⟩
  obtain_dep ⟨i, ib, ai⟩ := range.2.2 a ha
  obtain_dep ⟨z, hz, yz, zi⟩ := g.tree.2.2.2.2.1 b hb i ib y hy yb
  exact (sat a i).mp (spec a i ai) t ht.1
    ⟨z, hz, zi, g.tree.1.trans t y z (g.sub t ht.1) hy hz ty yz⟩

end InfinitaryCombinatorics.Suslin
