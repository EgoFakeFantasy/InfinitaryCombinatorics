import Formalizations.UniversalNull.ConeGeneric

/-! The cone and its upward generic give the same extension over all ground sets. -/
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
open Forest Insertion BooleanZF
variable (ord : Cond_order_d M D R D) (oc : Cond_order_d M C S C)
    (hu : M.mem u D)
    (cone : ∀ p, M.mem p C ↔ M.mem p D ∧ ent p u R)
    (le : ∀ p q, ent p q S ↔ M.mem p C ∧ M.mem q C ∧ ent p q R)
    {Ω : M.Domain → Prop} (gen : Generic_d M C S C Ω)
local_alias "largeG" => ConeUp M D R Ω
local_alias "Low" => extension_l M zf C S C Ω
local_alias "High" => extension_l M zf D R D largeG
variable (e : M.Domain → (Low).Domain)
    (ce : ∀ x t, Check_d M u x t → Qval_d M C S C Ω t (e x))
    (ι : M.Domain → (High).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D R D largeG t (ι x))

include ord oc hu cone le gen ce chk in
theoremₛ cone_extension (gb : (largeG) b) :
    ∃ m : (High).Domain → (Low).Domain, Function.Injective m ∧
      (∀ x v, (Low).mem v (m x) ↔ ∃ y, (High).mem y x ∧ m y = v) ∧
      ∀ x, m (ι x) = e x := by
  have gg := cone_generic Z ord hu cone le gen
  obtain_dep ⟨L,reg,law⟩ := cone_map Z ord hu cone le
  have gu : (largeG) u := by
    obtain_dep ⟨p,gp⟩ := gen.inhabited
    exact ⟨hu,p,gp,((cone _).mp (gen.proper _ gp).1).2⟩
  have pull : Pull_generic_d M L largeG = Ω := by
    funext p
    apply propext
    constructor
    · rintro ⟨q,pq,_,i,gi,iq⟩
      obtain ⟨hp,eq⟩ := (law _ _).mp pq
      exact gen.upward _ _ gi hp ((le _ _).mpr ⟨(gen.proper _ gi).1,hp,eq ▸ iq⟩)
    intro gp
    have pc := (gen.proper _ gp).1
    have pd := ((cone _).mp pc).1
    exact ⟨p,(law _ _).mpr ⟨pc,rfl⟩,pd,p,gp,ord.refl _ pd⟩
  have ext := reg.dense_extension_l zf oc ord gg gu
    (fun q hq => ⟨q,q,(law _ _).mpr ⟨(cone _).mpr ⟨hq.1,hq.2.2⟩,rfl⟩,ord.refl _ hq.1⟩)
  rw [pull] at ext
  obtain_dep ⟨f,vals,mem,inj,surj⟩ := ext
  obtain_dep ⟨m,inv⟩ := Classical.axiomOfChoice surj
  have left y : m (f y) = y := inj (inv _)
  refine ⟨m,fun _ _ h => (inv _).symm.trans ((congrArg f h).trans (inv _)),?_,?_⟩
  · intro x v
    constructor
    · intro h
      exact ⟨f v,inv x ▸ (mem _ _).mp h,left v⟩
    rintro ⟨y,hy,rfl⟩
    exact (mem _ _).mpr (by rw [inv,inv]; exact hy)
  intro x
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hu x
  have one y : ent u y L ↔ y = u :=
    (law _ _).trans ⟨And.right,fun e => ⟨(cone u).mpr ⟨hu,ord.refl _ hu⟩,e⟩⟩
  exact inj ((inv _).trans (qval_unique_l (check_map_change_l ord zf gg gb gu ι chk _ _ cs)
    (vals _ _ _ (ce _ _ cs) (nmap_check_l zf one cs cs))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
