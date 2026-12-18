import RandomShiftSeed
import Intermediate

/-! Trial indices, marked values, and their realization names under reindexing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
theoremₛ members (hull : Hsub_d pairs w χ I N) (hn : M.mem p N) (tn : M.mem H N)
    (ln : M.mem l N) (key : tagged z p H l) : M.mem z N := by
  obtain_dep ⟨u,zu,ph⟩ := key
  exact hull_pair Z hull (hull_pair Z hull hn tn ph) ln zu

section
variable {L : Structure.{u}} (z₀ : L.Models ZFC) (e₀ : M.Domain → L.Domain)
    (inj : Function.Injective e₀) (all : ∀ a y, L.mem y (e₀ a) ↔ ∃ u, M.mem u a ∧ e₀ u = y)
    {F₀ F₁ : L.Domain}

include inj all in
theoremₛ trial_image (hw : M.mem n w)
    (hf : L.IsSetFunction (pairing z₀) F₀)
    (move : Reindex_d (pairing z₀) (e₀ w) (e₀ f) F₀ F₁)
    (fn : M.IsSetFunction pairs f)
    (nz : Entry_d L (e₀ n) (e₀ z) F₀)
    (zy : ent z y f) (data : tagged y v T t) : Entry_d L (e₀ n) (e₀ v) F₁ := by
  obtain_dep ⟨W,seq⟩ := move.1
  obtain_dep ⟨u,_,nu⟩ := seq.2.2 _ ((image_member_l e₀ inj all).mpr hw)
  obtain_dep ⟨a,c,r,s,na,ac,tag⟩ := move.2 _ u nu
  have za := hf.2 _ _ _ nz na
  subst a
  obtain_dep ⟨a,d,ad,eq,rfl⟩ := image_entry_pull_l kp z₀.1 e₀ inj all ac
  have az := inj eq
  subst a
  have dy := fn.2 _ _ _ ad zy
  subst d
  exact (tag_eq tag (image_tag e₀ all data)).1 ▸ nu

include Z inj all in
theoremₛ pass_trial (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (hn : M.mem n w) (seq : L.IsSetFunction (pairing z₀) F₀)
    (move : Reindex_d (pairing z₀) (e₀ w) (e₀ f) F₀ F₁)
    (trial : Trial M e₀ F₀ n p H l) (hp : M.mem p D) (pn : M.mem p N)
    (hq : M.mem H Q) (hn' : M.mem H N) (hl : M.mem l w) :
    ∃ m K j T t d, Trial M e₀ F₁ n m K j ∧ M.mem m C ∧ M.mem m N ∧
      M.IsRestrictionOf pairs m p β ∧ M.mem K N ∧ Decisions_d M w C S K ∧
      M.mem j w ∧ M.SuccessorOf j l ∧ M.mem T Q ∧ M.mem T N ∧ Insert_d M J l H U T ∧
      M.mem t N ∧ Context_d M d w C D V T p j i Y ∧
      Pledge_d (M := M) aPlan (Definable.nilEnv b) b C S m d K t := by
  obtain_dep ⟨z,tag,nz⟩ := trial
  obtain_dep ⟨m,K,j,d,y,v,T,t,hm,rest,ht,mix,succ,dec,ctx,vk,yk,zy,plan⟩ :=
    tr.move z p H l tag hp hq hl
  have zn := members Z hull pn hn' (hull_nat Z hull wn l hl) tag
  have yn := hull_lookup Z hull tr.funcF tr.member zn zy
  obtain ⟨vn,tn,nt⟩ := tag_from Z hull yn yk
  obtain ⟨mn,kn,_⟩ := tag_from Z hull vn vk
  have nv := trial_image Z z₀ e₀ inj all hn seq move tr.funcF nz zy yk
  obtain_dep ⟨a,ha,aw⟩ := hull.1.1.2 l hl
  have ja := Z.1.eq_of_same_members j a (fun x => (succ x).trans (ha x).symm)
  exact ⟨m,K,j,T,t,d,⟨v,vk,nv⟩,hm,mn,rest,kn,dec,ja.symm ▸ aw,succ,ht,tn,mix,nt,ctx,plan⟩
end

/-- A checked trial commutes with any member-full injection, even
when its ambient sequence does not descend to the ground model. -/
theoremₛ trial_up {L L' : Structure.{u}} (z : L.Models ZFC) (z' : L'.Models ZFC)
    (e₀ : M.Domain → L.Domain) (e₁ : M.Domain → L'.Domain) (ι : L.Domain → L'.Domain)
    (inj : Function.Injective ι)
    (all : ∀ a y, L'.mem y (ι a) ↔ ∃ u, L.mem u a ∧ ι u = y)
    (eq : ∀ a, ι (e₀ a) = e₁ a) {F : L.Domain} (trial : Trial M e₀ F n p H l) :
    Trial M e₁ (ι F) n p H l := by
  obtain_dep ⟨a,ha,na⟩ := trial
  have hit := (image_entry_iff_l ι inj all (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
    z'.1 (e₀ n) (e₀ a) F).mp na
  rw [eq,eq] at hit
  exact ⟨a,ha,hit⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
