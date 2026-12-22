import Formalizations.UniversalNull.SampledQuotient

/-! The quotient, its recompletion and all voters are constructed in
one and the same extension. Countability refers to internal omega. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {I Q u v : M.Domain}


theoremₛ shared_order (left : BooleanZF.Cba_d pairs A R z)
    (right : BooleanZF.Cba_d pairs B S z) (shared : Shared_d pairs A R B S z b U)
    (hu : M.mem u U) (hv : M.mem v U) : ent u v R ↔ ent u v S := by
  obtain ⟨ca,cb,_,closed,_⟩ := shared
  obtain_dep ⟨m,ma⟩ := left.meet u v (ca u hu) (ca v hv)
  have mb := (closed u hu v hv m ma).2
  have a := (ma.2 u (ca u hu))
  have b' := (mb.2 u (cb u hu))
  constructor
  · intro uv
    have eq := ma.unique_l pairs left.order
      (BooleanZF.meet_of_le_l pairs left.order (ca u hu) (ca v hv) uv)
    exact (b'.mp (eq.symm ▸ right.order.refl u (cb u hu))).2
  intro uv
  have eq := mb.unique_l pairs right.order
    (BooleanZF.meet_of_le_l pairs right.order (cb u hu) (cb v hv) uv)
  exact (a.mp (eq.symm ▸ left.order.refl u (ca u hu))).2

variable {N : Structure.{u}} (L₀ : N.Models ZFC) (e : M.Domain → N.Domain)
  (inj : Function.Injective e) (full : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
local_alias "target" => kpair_interpretation_l N (And.left L₀)
  (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L₀)))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) L₀.1
local_alias "member" => image_member_l e inj full
variable {Ω : M.Domain → Prop} {Γ : N.Domain}
  (read : ∀ v, N.mem v Γ ↔ ∃ x, Ω x ∧ e x = v)
include inj full read

theoremₛ checked_sample (hw : M.IsOmega w)
    (left : BooleanZF.Cba_d pairs A R z) (right : BooleanZF.Cba_d pairs B S z)
    (sub : M.MemberSubset U A) (part : PositivePart_d M B S z D V)
    (gen : Generic_d M D V D Ω) (nonempty : ∃ h, M.mem h H)
    (small : M.CardinalLessOrEqual pairs H w)
    (maps : ∀ h, M.mem h H → Agreement_d pairs A R B S z U U h)
    (law : ∀ a, M.mem a A → ∃ p, Ceiling_d M R U a p ∧ Join_d pairs B S H a p) :
    SampledQuotient_d target (e w) (e A) (e R) (e z) (e U) Γ := by
  obtain_dep ⟨f,fn⟩ := small
  obtain_dep ⟨h,hh⟩ := nonempty
  have kn := ZF.modelsKP (ZFC.models_zf_l L₀)
  have hn := image_omega_kp_l e inj full zf kn hw
  have inGen x : N.mem (e x) Γ ↔ Ω x := (read (e x)).trans
    ⟨fun ⟨_,h',eq⟩ => inj eq ▸ h',fun g => ⟨x,g,rfl⟩⟩
  refine sample_quotient L₀ hn (checked_algebra Z L₀ e inj full left) ?_
    ⟨e h,(member).mpr hh⟩ ⟨e f,image_injection_l e inj full fn⟩ ?_ ?_
  · intro v hv
    obtain_dep ⟨u,hu,rfl⟩ := (full U v).mp hv
    exact (member).mpr (sub u hu)
  · intro v hv W cut
    obtain_dep ⟨g,hg,rfl⟩ := (full H v).mp hv
    have ag := maps g hg
    refine ⟨preimage_state Z L₀ e inj full read left right part gen ag cut,?_⟩
    intro y hy
    obtain_dep ⟨u,hu,rfl⟩ := (full U y).mp hy
    exact (preimage_hit Z L₀ e inj full read ag.1 cut (ag.2.2.2.2.2 u hu)).trans (inGen u).symm
  intro v hv
  obtain_dep ⟨a,ha,rfl⟩ := (full A v).mp hv
  obtain_dep ⟨p,⟨hp,least⟩,C,cut,sup⟩ := law a ha
  refine ⟨e p,⟨(member).mpr hp,?_⟩,?_⟩
  · intro y hy
    obtain_dep ⟨u,hu,rfl⟩ := (full U y).mp hy
    exact (edge p u R).symm.trans ((least u hu).trans (edge a u R))
  have cb : M.MemberSubset C B := by
    intro x hx
    obtain_dep ⟨g,hg,ax⟩ := (cut x).mp hx
    exact (maps g hg).1.output_mem_of_pairMember ax
  apply ((inGen p).trans (hit_join Z right part gen cb sup)).trans
  constructor
  · rintro ⟨x,gx,cx⟩
    obtain_dep ⟨g,hg,ax⟩ := (cut x).mp cx
    exact ⟨e g,(member).mpr hg,e x,(inGen x).mpr gx,(edge a x g).mp ax⟩
  rintro ⟨y,hy,t,gt,at'⟩
  obtain_dep ⟨g,hg,rfl⟩ := (full H y).mp hy
  obtain_dep ⟨x,gx,rfl⟩ := (read t).mp gt
  exact ⟨x,gx,(cut x).mpr ⟨g,hg,(edge a x g).mpr at'⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
