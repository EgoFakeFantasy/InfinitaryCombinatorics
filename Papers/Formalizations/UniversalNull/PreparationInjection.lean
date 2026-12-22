import Formalizations.UniversalNull.PreparationSubset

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

theoremₛ injection_down {N : Structure.{u}} (Z' : N.Models ZFC)
    (m : M.Domain → N.Domain) (one : Function.Injective m)
    (all : ∀ x y, N.mem y (m x) ↔ ∃ a, M.mem a x ∧ m a = y)
    (h : N.IsSetInjectionFromTo (pairing Z') (m T) (m Y) (m I)) : card Y I := by
  have edge := image_entry_iff_l m one all (KP.exists_pair kp) Z'.1
  obtainₛ f,ff,read := ⟪y ∈ Y ↦ i ∈ I | entry_sat_l(y,i,T)⟫ using pairs
  case total =>
    intro y hy
    obtain_dep ⟨v,hv,yv⟩ := h.1.2.2 (m y) ((all Y _).mpr ⟨y,hy,rfl⟩)
    obtain_dep ⟨i,_,rfl⟩ := (all I v).mp hv
    exact ⟨i,(edge y i T).mpr yv⟩
  case unique =>
    exact fun y _ i j yi yj =>
      one (h.1.1.2 _ _ _ ((edge y i T).mp yi) ((edge y j T).mp yj))
  case bound =>
    exact fun y i _ yi =>
      (image_member_l m one all).mp (h.1.output_mem_of_pairMember ((edge y i T).mp yi))
  exact ⟨f,ff,fun x y i xi yi => one (h.2 _ _ _ ((edge x i T).mp ((read x i).mp xi).2)
    ((edge y i T).mp ((read y i).mp yi).2))⟩

include prep gen gb chk full inj in
/-- Capture by the range of an injection. For any one output it is enough
to read whether some input was assigned to it. Its actual input is
unique in the final extension, even if the name was not forced injective
by the weakest condition. -/
theoremₛ injection_rows (small : card I a) (pr : prod X Y I)
    {F : (target).Domain} (hf : (target).IsSetInjectionFromTo (pairing ez) F (ι Y) (ι I)) :
    ∃ e H, M.mem e D ∧ (∃ p, M.mem p e ∧ Ω p) ∧
      ∀ x, M.mem x X → ((target).mem (ι x) F ↔ ∃ p, (M.mem p e ∧ Ω p) ∧ ent x p H) := by
  obtain_dep ⟨t,_,val⟩ := value_name_l (M := M) (B := B) (R := R) (z := B) (U := Ω) F
  obtain_dep ⟨H,K,bits,meaning⟩ := RowQuotient.name_bits Z prep.sys.order X b t
  obtainₛ T,join := ⟪I ∪ B⟫
  obtainₛ U,graph,rule := ⟪i,q ∈ T | ∃ y ∈ Y, ∃ x, kpair_sat_l(x,y,i) ∧ entry_sat_l(x,q,H)⟫ using pairs
  obtain_dep ⟨d,hd,bd⟩ := prep.sys.located b (gen.proper b gb).1 (gen.proper b gb).2
  obtain_dep ⟨e,he,_,meet,read⟩ := read_small Z prep gen hd ⟨b,bd,gb⟩ small U (by
    intro i hi p q hp hq ip
    obtain_dep ⟨it,_,y,hy,x,hx,xp⟩ := (rule i p).mp ip
    exact (rule i q).mpr ⟨it,(join q).mpr (.inr hq.1),y,hy,x,hx,(bits.down p q hp hq.1 hq.2.2 x).1 xp⟩)
  refine ⟨e,H,he,meet,?_⟩
  intro x hx
  have eval := (meaning Ω gen gb ι chk F val x hx).1
  refine ⟨?_,fun ⟨p,hp,xp⟩ => eval.mpr ⟨p,hp.2,xp⟩⟩
  intro fx
  obtain_dep ⟨y,hy,i,hi,xy⟩ := (pr x).mp hx
  obtain_dep ⟨q,gq,xq⟩ := eval.mp fx
  have iq := (rule i q).mpr ⟨(join i).mpr (.inl hi),(join q).mpr (.inr (gen.proper q gq).1),
    y,hy,x,xy,xq⟩
  obtain_dep ⟨p,hp,ip⟩ := (read i hi).mp ⟨q,gq,iq⟩
  obtain_dep ⟨_,_,u,hu,v,vu,vp⟩ := (rule i p).mp ip
  have hv := (pr v).mpr ⟨u,hu,i,hi,vu⟩
  have fv := (meaning Ω gen gb ι chk F val v hv).1.mpr ⟨p,hp.2,vp⟩
  have same := inj (hf.2 (ι u) (ι y) (ι i) ⟨ι v,image_kpair_l ι full vu,fv⟩
    ⟨ι x,image_kpair_l ι full xy,fx⟩)
  subst u
  exact ⟨p,hp,(pairs).unique vu xy ▸ vp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
