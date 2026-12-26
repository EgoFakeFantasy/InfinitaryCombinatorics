import InfinitaryCombinatorics.InnerModel.Lists.CriticalShift

/-! # Clubs of small supports in a finite-support layer

Close under one ordinal bound for each ordinal's support. At each
closure point all earlier ordinals are fixed by every shift starting
there, even for a layer not presented with a particular history.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (E : Extensional M) in
private set_predicate ShortSupport / shortSupport_m (S x a) in M using E :=
  ⟪∃ p, rd_entry0_sat_l(x,p,S) ∧ p ⊆ a⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {w μ Y H S β : M.Domain}

/-- A finite support need not be unique. Only an upper bound is chosen. -/
theoremₛ support_club (hw : M.IsOmega w) (wm : M.mem w μ)
    (reg : M.IsRegularCardinal I μ) (s : Fs_layer_d k w μ Y H S) :
    ∃ E, Oc_club_d μ E ∧ ∀ i, M.mem i E → ∀ ⦃l f g⦄, Ot_shift_d I μ i l f →
      Rd_entry_d f g H → ∀ x, M.mem x i → Rd_entry_d x x g := by
  have mo := reg.isCardinal.1
  obtain ⟨seq,hseq⟩ := reg.hasCofinalSequence
  have lim := hseq.isLimitOrdinal
  let φ : BinarySchema 1 := ⟨closedₛ shortSupport_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have sat x y : φ.denote ρ x y ↔ ShortSupport (M := M) S x y := by
    simp only [φ,schema_read,shortSupport_sat_l Z.1]; rfl
  have total x (xm : M.mem x μ) : ∃ y, M.mem y μ ∧ φ.denote ρ x y := by
    obtain_dep ⟨p,xp⟩ := s.total x (s.trans μ s.index x xm)
    obtain ⟨_,fin,sub⟩ := s.finite xp
    by_cases ne : ∃ u, M.mem u p
    · obtain_dep ⟨a,ap,max⟩ := ZF.finite_max_l I Z hw mo fin sub ne
      obtain_dep ⟨b,bm,ab⟩ := lim.2.2 a (sub a ap)
      exact ⟨b,bm,(sat x b).mpr ⟨p,xp,fun t tp =>
        (max t tp).elim ((mo.mem bm).transitive _ ab t) (fun eq => eq.symm ▸ ab)⟩⟩
    exact ⟨w,wm,(sat x w).mpr ⟨p,xp,fun t tp => (ne ⟨t,tp⟩).elim⟩⟩
  obtain_dep ⟨F,fn,row⟩ := zf_least_in_ordinal_l Z φ ρ mo total
  obtain_dep ⟨E,ce,closed⟩ := oc_fn_club_l I Z hw wm reg fn
  refine ⟨E,ce,?_⟩
  intro i ie l f g shift fg x xi
  obtain ⟨im,_,cl⟩ := (closed i).mp ie
  obtain_dep ⟨y,_,xy⟩ := fn.2.1 x (mo.transitive i im x xi)
  obtain_dep ⟨p,xp,sub⟩ := (sat x y).mp (row x y xy).2.2
  exact (s.action shift fg).fixed xp fun z zp =>
    shift.fix_l I ((mo.mem im).transitive y (cl x y xi xy) z (sub z zp))

/-- A fixed tail together with a gap in the support fixes the entire object. -/
theoremₛ fixed_before_limit (hw : M.IsOmega w) (s : Fs_system_d k w μ Y H S)
    (ob : M.IsOrdinal β) (fixed : Oc_fixed_d k μ β) {q : M.Domain} (qy : M.mem q Y)
    {a : M.Domain} (ab : M.mem a β) :
    ∃ t, M.mem t β ∧ ∀ ⦃i l f g⦄, M.mem t i → M.mem i β → M.mem l β →
      Ot_shift_d I μ i l f → Rd_entry_d f g H → Rd_entry_d q q g := by
  obtain_dep ⟨p,qp⟩ := s.total q qy
  obtain ⟨_,fin,sub⟩ := s.finite qp
  obtainₛ B,read := ⟪u ∈ p | u ∈ β⟫
  have small : M.MemberSubset B p := fun z zb => ((read z).mp zb).1
  have below : M.MemberSubset B β := fun z zb => ((read z).mp zb).2
  have bound : ∃ t, M.mem t β ∧ ∀ z, M.mem z B → M.mem z t ∨ z = t := by
    by_cases ne : ∃ z, M.mem z B
    · obtain_dep ⟨t,tb,mx⟩ := ZF.finite_max_l I Z hw ob (ZF.finite_subset_l I Z fin small) below ne
      exact ⟨t,below t tb,mx⟩
    exact ⟨a,ab,fun z zb => (ne ⟨z,zb⟩).elim⟩
  obtain_dep ⟨t,tb,mx⟩ := bound
  refine ⟨t,tb,?_⟩
  intro i l f g ti ib lb sh fg
  apply (s.action sh fg).fixed qp
  intro z zp
  by_cases zb : M.mem z β
  · exact sh.fix_l I ((mx z ((read z).mpr ⟨zp,zb⟩)).elim
      ((ob.mem ib).transitive t ti z) (fun eq => eq.symm ▸ ti))
  exact fixed sh lb z (sub z zp) zb

end InfinitaryCombinatorics.DoddJensen.Guessing
