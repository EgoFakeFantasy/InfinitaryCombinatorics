import Formalizations.UniversalNull.PreparationReading

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen gb chk full in
theoremₛ subset_at_stage {Y : (target).Domain} (sub : (target).MemberSubset Y (ι I))
    (he : M.mem e D) (rel : ∀ x y, ent x y V ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (hp : M.mem p e) (gp : Ω p)
    (rows : ∀ i, M.mem i I → ((target).mem (ι i) Y ↔ ∃ q, (M.mem q e ∧ Ω q) ∧ ent i q H)) :
    Generic_d M e V e (fun q => M.mem q e ∧ Ω q) ∧
    ∃ (j : M.Domain → (loc).Domain) (m : (loc).Domain → (target).Domain),
      (∀ x t, Check_d M p x t → Qval_d M e V e (fun q => M.mem q e ∧ Ω q) t (j x)) ∧
      (∀ x y, (loc).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) ∧ Function.Injective j ∧
      (∀ x y, (target).mem y (m x) ↔ ∃ a, (loc).mem a x ∧ m a = y) ∧ Function.Injective m ∧
      (∀ x, m (j x) = ι x) ∧ ∃ X, (loc).MemberSubset X (j I) ∧ m X = Y := by
  obtain_dep ⟨g,j,m,checks,all,one,all',one',comm⟩ :=
    prep.sys.restriction Z gen he rel hp gp gb ι chk
  have ord := prep.sys.restricted_order Z he rel
  obtain_dep ⟨X,sm,eval⟩ := evaluate_rows Z ord g (show M.mem p e ∧ Ω p from ⟨hp,gp⟩)
    j checks all one I H
  refine ⟨g,j,m,checks,all,one,all',one',comm,X,sm,(ez).1.eq_of_same_members _ _ ?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨v,hv,rfl⟩ := (all' X y).mp hy
    obtain_dep ⟨i,hi,rfl⟩ := (all I v).mp (sm v hv)
    rw [comm]
    exact (rows i hi).mpr ((eval i hi).mp hv)
  intro hy
  obtain_dep ⟨i,hi,rfl⟩ := (full I y).mp (sub y hy)
  exact (all' X _).mpr ⟨j i,(eval i hi).mpr ((rows i hi).mp hy),comm i⟩

include prep gen gb chk full in
theoremₛ read_subset (hd : M.mem d D) (hit : ∃ p, M.mem p d ∧ Ω p)
    (small : card I a) {Y : (target).Domain} (sub : (target).MemberSubset Y (ι I)) :
    ∃ e, M.mem e D ∧ ent e d S ∧ (∃ q, M.mem q e ∧ Ω q) ∧
    ∀ V, (∀ x y, ent x y V ↔ M.mem x e ∧ M.mem y e ∧ ent x y R) →
    ∀ p, M.mem p e → Ω p →
    Generic_d M e V e (fun q => M.mem q e ∧ Ω q) ∧
    ∃ (j : M.Domain → (loc).Domain) (m : (loc).Domain → (target).Domain),
      (∀ x t, Check_d M p x t → Qval_d M e V e (fun q => M.mem q e ∧ Ω q) t (j x)) ∧
      (∀ x y, (loc).mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y) ∧ Function.Injective j ∧
      (∀ x y, (target).mem y (m x) ↔ ∃ a, (loc).mem a x ∧ m a = y) ∧ Function.Injective m ∧
      (∀ x, m (j x) = ι x) ∧ ∃ X, (loc).MemberSubset X (j I) ∧ m X = Y := by
  obtain_dep ⟨e,H,he,ed,meet,rows⟩ := read_bits Z prep gen gb ι chk hd hit small Y
  exact ⟨e,he,ed,meet,fun _ rel _ hp gp =>
    subset_at_stage Z prep gen gb ι chk full sub he rel hp gp rows⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
