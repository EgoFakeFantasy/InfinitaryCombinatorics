import Formalizations.UniversalNull.PrescribedGeneric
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
variable (prep : Prepared pairs w a B R D S) (hv : M.mem v D)
    (rel : ∀ x y, ent x y L ↔ M.mem x v ∧ M.mem y v ∧ ent x y R)
    {Γ : M.Domain → Prop} (g₀ : Generic_d M v L v Γ)
    (hs : M.mem s D) (ht : M.mem t D) (hu : M.mem u D)
    (us : ent u s S) (ut : ent u t S)
local_alias "Base" => extension_l M zf v L v Γ
local_alias "zBase" => preserves_zfc_l (prep.sys.restricted_order Z hv rel) Z g₀

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate TwinProjection_d / twinProjection_m (s t u v R F G) in M using I₀ :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(F,s,t) ∧
    Formula.satisfies_isFunctionFromTo_iff(G,s,v) ∧
    (∀ p ∈ s, ∀ q ∈ s, ∀ p' q', entry_sat_l(p,p',F) → entry_sat_l(q,q',F) →
      (entry_sat_l(p,q,R) ↔ entry_sat_l(p',q',R))) ∧
    (∀ p ∈ s, ∀ x y, entry_sat_l(p,x,F) → entry_sat_l(p,y,G) → ∀ a ∈ u,
      (entry_sat_l(a,p,R) ∨ entry_sat_l(a,x,R)) → entry_sat_l(a,y,R)) ∧
    ∀ p ∈ s, ∀ q ∈ s, ∀ r x y, entry_sat_l(q,r,F) → entry_sat_l(p,x,G) → entry_sat_l(q,y,G) →
      ∀ z ∈ v, entry_sat_l(z,x,R) → entry_sat_l(z,y,R) →
      ∃ l ∈ u, entry_sat_l(l,p,R) ∧ entry_sat_l(l,r,R) ∧
        ∀ d ∈ v, entry_sat_l(d,z,R) → ∃ m ∈ u, entry_sat_l(m,l,R) ∧ entry_sat_l(m,d,R)⟫
end

def Accepted (M : Structure.{u}) (G : M.Domain) (Γ : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∃ x, Entry_d M p x G ∧ Γ x

include prep hv rel g₀ hs ht hu in
theoremₛ twin_extension (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (tw : TwinProjection_d pairs s t u v R F G) (hp : M.mem p s) (hq : M.mem q s)
    (ap : Accepted M G Γ p) (aq : Accepted M G Γ q) (qr : ent q r F) :
    ∃ Ω, Generic_d M B R B Ω ∧ (∃ x, M.mem x u ∧ Ω x) ∧ Ω p ∧ Ω r ∧
      ∀ z, M.mem z v → (Γ z ↔ Ω z) := by
  obtain_dep ⟨x,px,gx⟩ := ap
  obtain_dep ⟨y,qy,gy⟩ := aq
  obtain_dep ⟨z,gz,zx,zy⟩ := g₀.directed _ _ gx gy
  obtain_dep ⟨l,hl,lp,lr,red⟩ := tw.2.2.2.2 p hp q hq r x y qr px qy z (g₀.proper _ gz).1
    ((rel _ _).mp zx).2.2 ((rel _ _).mp zy).2.2
  obtainₛ I,_fi,eq := ⟪i ∈ v ↦ j ∈ v | j = i⟫ using pairs
  have live : CompatibleWith M B R I Γ l := by
    refine ⟨(prep.sys.inside _ hu _ hl).1,?_⟩
    intro a ga b ab
    obtain ⟨ha,rfl⟩ := (eq _ _).mp ab
    obtain_dep ⟨d,gd,dz,da⟩ := g₀.directed _ _ gz ga
    obtain_dep ⟨m,hm,ml,md⟩ := red d (g₀.proper _ gd).1 ((rel _ _).mp dz).2.2
    have ok := prep.sys.inside _ hu _ hm
    exact ⟨m,⟨ok.1,ok.2,ml⟩,prep.sys.order.trans _ _ _ ok.1
      (prep.sys.inside _ hv _ (g₀.proper _ gd).1).1 (prep.sys.inside _ hv _ ha).1 md
      ((rel _ _).mp da).2.2⟩
  obtain_dep ⟨Ω,gen,gl,fix⟩ := prescribed_generic Z (prep.sys.restricted_order Z hv rel) prep.sys.order
    (prep.sys.restricted_map Z hv rel eq) g₀ enum onto live
  exact ⟨Ω,gen,⟨l,hl,gl⟩,gen.upward _ _ gl (prep.sys.inside _ hs _ hp).1 lp,
    gen.upward _ _ gl (prep.sys.inside _ ht _ (tw.1.1.1.output_mem_of_pairMember qr)).1 lr,
    fun z hz => fix z z ((eq z z).mpr ⟨hz,rfl⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
