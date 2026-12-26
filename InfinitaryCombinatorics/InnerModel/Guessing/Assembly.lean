import InfinitaryCombinatorics.InnerModel.Guessing.Rows
import InfinitaryCombinatorics.InnerModel.Guessing.Pull

/-! # Assembly of the internal witnesses for Pr

The primary tables hit all sufficiently large sets at their own stage.
A second hypothesis supplies a hit strictly below a limit. The
cofinality argument then places it at an earlier accumulation point of
the club, with a strictly small trace of the test.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w μ θ κ d E F R P : M.Domain}

theoremₛ assemble (hw : M.IsOmega w) (ik : M.IsInfiniteCardinal I w κ)
    (cm : M.IsCardinal I μ) (km : M.mem κ μ) (tk : M.MemberSubset θ κ)
    (cf : M.IsCofinality I d κ) (wd : M.mem w d)
    (club : Oc_club_d μ E) (mul : ∀ j, M.mem j E → Multiple I w j)
    (fn : M.IsSetFunctionFromTo I F μ R)
    (width : ∀ j, M.mem j E → ∀ x D, M.PairMember I x D F →
      Endpoint x j → M.CardinalLessOrEqual I D j)
    (covers : ∀ x D, M.PairMember I x D F → Covers I w θ x D)
    (early : ∀ X, M.MemberSubset X μ → OfType I X κ → ∀ γ, M.mem γ μ →
      M.MemberSubset X γ → Oc_acc_d X γ → Oc_acc_d E γ → M.IsCofinality I d γ →
      ∃ x, M.mem x γ ∧ ∃ D, M.PairMember I x D F ∧ ∃ T, M.mem T D ∧ Hit I w T X) :
    LocalPr I w μ κ := by
  obtain_dep ⟨P,rows,access⟩ := cumulative_graph C hw cm.1 club mul fn width
  refine ⟨ik,cm,km,E,P,club,mul,rows,?_,?_⟩
  · intro X xm ot γ gm xg acc ea
    have go := cm.1.mem gm
    have cg := test_cofinality C go xg acc ot cf
    obtain_dep ⟨x,hx,D,p,T,td,hit⟩ := early X xm ot γ gm xg acc ea cg
    obtain_dep ⟨j,jg,xj,ej⟩ := acc_between C hw wd cg ea hx
    have jm := cm.1.transitive γ gm j jg
    have jo := cm.1.mem jm
    have je := club.1.2 j jm ej
    obtain_dep ⟨Q,q,cum⟩ := access j je
    have t := (covers x D p).1 T td
    obtain_dep ⟨U,cut,table,meet,_⟩ :=
      trim_hit C hw jo (fun y h => jo.transitive x xj y (t.1 y h)) t.2 hit
    have avail : Available I F j T := ⟨x,Or.inl xj,D,p,td⟩
    exact ⟨j,jg,ej,test_trace C go xg acc ot jg,Q,q,U,
      (cum U).mpr ⟨table,T,avail,cut⟩,meet⟩
  intro i j step X xj low ot
  have je := step.2.1
  have jo := cm.1.mem (club.1.1 j je)
  obtain_dep ⟨r,rank⟩ := ot
  have eq : M.Equinumerous I X κ := ⟨r,rank.2.1⟩
  have large := transLE C (subset_le C tk) (equi_le C (eq.symm Z I))
  obtain_dep ⟨D,_,p⟩ := fn.2.2 j (club.1.1 j je)
  have family := covers j D p
  obtain_dep ⟨T,td,hit⟩ := family.2 X xj large
  have t := family.1 T td
  obtain_dep ⟨U,cut,table,meet,a,ax,bound⟩ := trim_hit C hw jo t.1 t.2 hit
  obtain_dep ⟨Q,q,cum⟩ := access j je
  have avail : Available I F j T := ⟨j,Or.inr rfl,D,p,td⟩
  refine ⟨Q,q,U,(cum U).mpr ⟨table,T,avail,cut⟩,table.1,?_,meet⟩
  intro x h
  have xx := bound x h
  rcases KP.ordinal_trichotomy_l k (jo.mem step.2.2.1) (jo.mem (xj a ax)) with e | ia | ai
  · exact e.symm ▸ xx
  · exact (jo.mem (table.1 x h)).transitive a xx i ia
  exact (low a ax ai).elim

theoremₛ hit_mono {X Y T : M.Domain} (small : M.CardinalLessOrEqual I T w)
    (xy : M.MemberSubset X Y) (hit : Hit I w T X) : Hit I w T Y := by
  obtain_dep ⟨B,cap,eq⟩ := hit
  exact hit_of_piece C small (fun a h => xy a ((cap a).mp h).2)
    (fun a h => ((cap a).mp h).1) (equi_le C (eq.symm Z I))

end InfinitaryCombinatorics.DoddJensen.Guessing
