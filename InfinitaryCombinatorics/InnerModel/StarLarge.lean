import InfinitaryCombinatorics.InnerModel.StarSmall
import InfinitaryCombinatorics.InnerModel.StarAvoid

/-! # The diagonal assignment against finite selections

For Menger use a dominating family, one extra natural m taking care
of the finite exceptions. For Hurewicz an unbounded family suffices,
and any m will do. The assignment is a member of the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Assigned / assigned_m (w P H J i p h m) in M using I :=
  ⟪p ∈ P ∧ h ∈ H ∧ m ∈ w ∧ Reserved(J,p,h,m,i) ∧
    ∀ l, ¬ Formula.satisfies_orderedPairMem_iff(l,i,p)⟫

set_predicate Follows / follows_m (w P H J R i f) in M using I :=
  ⟪∀ p h m, Assigned(w,P,H,J,i,p,h,m) → AvoidList(R,i,p,h,m,f)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ N R D P H s t i f h p g m F b d : M.Domain}

theoremₛ diagonalRows (hw : M.IsOmega w) (ck : M.IsUncountableCardinal I w κ)
    (sp : M.IsFunctionSpace I N w w) (ad : AdSeq I w D κ R)
    (base : SupportBase I w κ s P) (ps : M.CardinalLessOrEqual I P κ)
    (sub : M.MemberSubset H N) (hs : M.CardinalLessOrEqual I H κ) :
    ∃ F, M.IsSetFunctionFromTo I F κ N ∧ ∀ p, M.mem p P → ∀ h, M.mem h H →
      ∀ m, M.mem m w → ∃ i f, M.PairMember I i f F ∧ AvoidList I R i p h m f := by
  obtain_dep ⟨Y, J, inj, fresh⟩ := reserveRows C hw ck base ps hs
  let φ : BinarySchema 5 := ⟨closedₛ follows_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨Fin.cases w (Fin.cases P (Fin.cases H (Fin.cases J (fun _ => R)))), fun _ => w⟩
  have read i f : φ.denote ρ i f ↔ Follows I w P H J R i f := readₛ follows_sat_l I ..
  obtain_dep ⟨F, fn, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := κ) (Y := N) (by
    intro i ik
    by_cases has : ∃ p h m, Assigned I w P H J i p h m
    · obtain_dep ⟨p, h, m, pp, hh, mw, tag, out⟩ := has
      obtain_dep ⟨f, nf, avoid⟩ := avoidFunction C hw sp ad ik (base.2.1 p pp) out (sub h hh) mw
      refine ⟨f, nf, (read i f).mpr ?_⟩
      intro q g n assigned
      obtain ⟨rfl, rfl, rfl⟩ := reserved_unique C inj tag assigned.2.2.2.1
      exact avoid
    obtainₛ e, refl := ⟪idₛ(w)⟫ using I via Z
    exact ⟨e, (sp e).mpr refl.1.1, (read i e).mpr
      fun p h m hit => (has ⟨p, h, m, hit⟩).elim⟩)
  refine ⟨F, fn, ?_⟩
  intro p pp h hh m mw
  obtain_dep ⟨i, ik, tag, out⟩ := fresh p pp h hh m mw
  obtain_dep ⟨f, _, e⟩ := fn.2.2 i ik
  exact ⟨i, f, e, (read i f).mp (graph i f e) p h m ⟨pp, hh, mw, tag, out⟩⟩

theoremₛ notMenger (hw : M.IsOmega w) (ck : M.IsUncountableCardinal I w κ)
    (sp : M.IsFunctionSpace I N w w) (ad : AdSeq I w D κ R)
    (cov : ¬ M.mem s w → Blocks I κ w κ)
    (hd : Ev_d_d I w N d) (le : M.MemberSubset d κ) (tm : M.mem t w) :
    ¬ StarRows I w N κ R s t := by
  intro ok
  obtain_dep ⟨P, ps, base⟩ := numberedSupports C ck cov
  obtain_dep ⟨H, dom, _, bound⟩ := hd.1
  obtainₛ _, inc := ⟪d ↪ κ⟫ using I via le
  obtain_dep ⟨F, fn, diag⟩ := diagonalRows C hw ck sp ad base ps dom.1
    (ZF.exists_compositionInjection Z I bound inc)
  obtain_dep ⟨p, pp, g, gn, success⟩ := ok P base F fn
  have gf := (sp g).mp gn
  obtain_dep ⟨h, hh, z, zw, late⟩ := dom.2 g gn
  obtain_dep ⟨a, aw, early⟩ := fe_prefix_bound_l I Z hw zw gf
  obtain_dep ⟨i, f, e, avoid⟩ := diag p pp h hh a aw
  obtain_dep ⟨n, nw, hit⟩ := (success i f e).1 tm
  obtain_dep ⟨b, _, nb⟩ := ((sp _).mp (fn.output_mem_of_pairMember e)).2.2 n nw
  obtain_dep ⟨u, _, nu⟩ := gf.2.2 n nw
  obtain_dep ⟨v, vw, nv⟩ := ((sp _).mp (dom.1 h hh)).2.2 n nw
  have safe := avoid n b nb v nv
  by_cases nz : M.mem n z
  · exact missed C sp fn gf e nb nu (((hw.isOrdinal K).mem aw).transitive u (early n u nz nu))
      safe.2 hit
  have uv : M.MemberSubset u v := (late n nw nz u v nu nv).elim
    (fun uv => ((hw.isOrdinal K).mem vw).transitive u uv) (fun e x m => e ▸ m)
  exact missed C sp fn gf e nb nu uv safe.1 hit

theoremₛ notHurewicz (hw : M.IsOmega w) (ck : M.IsUncountableCardinal I w κ)
    (sp : M.IsFunctionSpace I N w w) (ad : AdSeq I w D κ R)
    (cov : ¬ M.mem s w → Blocks I κ w κ)
    (hb : Ev_b_d I w N b) (le : M.MemberSubset b κ) (tm : ¬ M.mem t w) :
    ¬ StarRows I w N κ R s t := by
  intro ok
  obtain_dep ⟨P, ps, base⟩ := numberedSupports C ck cov
  obtain_dep ⟨H, sub, unbound, _, bound⟩ := hb.1
  obtainₛ _, inc := ⟪b ↪ κ⟫ using I via le
  obtain_dep ⟨F, fn, diag⟩ := diagonalRows C hw ck sp ad base ps sub
    (ZF.exists_compositionInjection Z I bound inc)
  obtain_dep ⟨p, pp, g, gn, success⟩ := ok P base F fn
  have gf := (sp g).mp gn
  apply unbound
  refine ⟨g, gn, ?_⟩
  intro h hh
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨i, f, e, avoid⟩ := diag p pp h hh z zw
  obtain_dep ⟨a, aw, late⟩ := (success i f e).2 tm
  have hf := (sp h).mp (sub h hh)
  obtain_dep ⟨n, v, u, nw, na, nv, nu, uv⟩ := strictWin C hw hf gf fail aw
  obtain_dep ⟨r, _, nr⟩ := ((sp _).mp (fn.output_mem_of_pairMember e)).2.2 n nw
  exact missed C sp fn gf e nr nu
    (((hw.isOrdinal K).mem (hf.output_mem_of_pairMember nv)).transitive u uv)
    (avoid n r nr v nv).1 (late n nw na)

end InfinitaryCombinatorics.DoddJensen
