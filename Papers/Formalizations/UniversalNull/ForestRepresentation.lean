import Formalizations.UniversalNull.ForestProductLaw
import Formalizations.UniversalNull.LabelAction
import Formalizations.UniversalNull.SpatialGroup

/-! The whole group of ground prefix maps acts on the completed two-step forest, with its original indexing. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate MountedMove_d / mountedMove_m (w P X v L d A T C g Y O f h) in M using Λ₀ :=
  ⟪(∃ n ∈ w, Prefix.pieces_sat_l(w,P,X,n,f)) ∧
    ∃ H, forestMotion_sat_l(w,P,v,L,d,A,T,f,H) ∧ RandomInput.diagonal_sat_l(v,L,C,g,H,Y,O,h)⟫

local_alias "move" => MountedMove_d pairs w P X v L d A T C g Y O

theoremₛ mounted_order (mv : move f h) :
    M.IsSetBijectionFromTo pairs h Y Y ∧
    ∀ x y u r, ent x u h → ent y r h → (ent x y O ↔ ent u r O) := by
  obtain_dep ⟨_,_,_,diag⟩ := mv
  exact ⟨diag.1,diag.2.1⟩

include hw py ord hd top names onto prodX id pool step dst reg in
theoremₛ mounted_move (hN : M.mem N w) (fp : Pieces_d pairs w P X N f) : ∃ h, move f h := by
  obtain_dep ⟨H,one⟩ := forest_motion_name Z hw py ord hd top names enum onto prodX hN fp
  have aut := forest_motion_aut Z ord hd top names enum onto one
  obtain_dep ⟨h,diag⟩ :=
    stationary_lift Z enum onto ord top names.1 names.2.1 pool step id aut dst reg
  exact ⟨h,⟨N,hN,fp⟩,H,one,diag⟩

include ord hd top names onto prodX id pool step reg in
theoremₛ mounted_comp (m₁ : move f₁ h₁) (m₂ : move f₂ h₂) (m₃ : move f₃ h₃)
    (comp : ∀ k x l y, Prefix.Point_d M f₃ k x l y ↔
      ∃ i a, Prefix.Point_d M f₁ k x i a ∧ Prefix.Point_d M f₂ i a l y)
    (ab : ent a c h₁) (cy : ent c y h₂) : ent a y h₃ := by
  obtain_dep ⟨piece,H₁,one,d₁⟩ := m₁
  obtain_dep ⟨_,_,fp⟩ := piece
  obtain_dep ⟨_,H₂,two,d₂⟩ := m₂
  obtain_dep ⟨_,H₃,three,d₃⟩ := m₃
  have au₁ := forest_motion_aut Z ord hd top names enum onto one
  have au₂ := forest_motion_aut Z ord hd top names enum onto two
  have ha := d₁.1.1.1.input_mem_of_pairMember ab
  have hy := d₂.1.1.1.output_mem_of_pairMember cy
  obtain_dep ⟨r,hr,ar⟩ := d₃.1.1.1.2.2 a ha
  have same x (hx : M.mem x C) : M.mem x r ↔ M.mem x y := by
    obtain_dep ⟨u,hu,xu⟩ := fibre_forward Z enum onto ord top names.1 names.2.1 pool step id au₂ hx
    obtain_dep ⟨l,_,ul⟩ := fibre_forward Z enum onto ord top names.1 names.2.1 pool step id au₁ hu
    have xl := forest_match_product Z ord hd top names enum onto prodX id step fp comp
      one two three xu ul
    exact (((d₃.2.2 a r).mp ar).2.2 x l xl).trans
      ((((d₂.2.2 c y).mp cy).2.2 x u xu).trans (((d₁.2.2 a c).mp ab).2.2 u l ul)).symm
  have eq := Z.1.eq_of_same_members r y fun x =>
    ⟨fun h => (same x ((((reg.1 r).mp hr).1 x h).1)).mp h,
      fun h => (same x ((((reg.1 y).mp hy).1 x h).1)).mpr h⟩
  exact eq ▸ ar

variable (fam : Family_d pairs w P X F)
include hw py ord hd top names onto prodX id pool step dst reg fam in
theoremₛ forest_representation :
    ∃ G' Γ, LabelAction_d pairs F Y O G' Γ ∧ card G' F ∧
      ∀ f h, ent f h Γ ↔ M.mem f F ∧ move f h := by
  obtainₛ Q,space := ⟪Y ⟶ Y⟫ using pairs
  have lifts {n f} (hn : M.mem n w) (fp : Pieces_d pairs w P X n f) : ∃ h, move f h :=
    mounted_move Z hw py ord hd top names enum onto prodX id pool step dst reg hn fp
  obtainₛ Γ,ff,read := ⟪f ∈ F ↦ h ∈ Q | mountedMove_sat_l(w,P,X,v,L,d,A,T,C,g,Y,O,f,h)⟫ using pairs
  case total =>
    intro f hf
    obtain_dep ⟨n,hn,fp⟩ := (fam f).mp hf
    exact lifts hn fp
  case unique =>
    intro f hf h₁ h₂ one two
    obtain_dep ⟨n,_,fp⟩ := (fam f).mp hf
    exact lift_unique Z hw prodX (move := move) (fun h => mounted_order Z h)
      (fun {_ _ _ _ _ _} i j k p {_ _ _} uv vy =>
        mounted_comp Z ord hd top names enum onto prodX id pool step reg i j k p uv vy) lifts fp one two
  case bound => exact fun _ h _ one => (space h).mpr (mounted_order Z one).1.1.1
  obtainₛ G',ran := ⟪ranₛ(Γ)⟫
  refine ⟨G',Γ,⟨⟨ff.1,ff.2.1,?_⟩,ran,?_,?_⟩,family_size Z ff ran,read⟩
  · intro f hf
    obtain_dep ⟨h,_,fh⟩ := ff.2.2 _ hf
    exact ⟨h,(ran h).mpr ⟨f,fh⟩,fh⟩
  · intro h hh
    obtain_dep ⟨f,fh⟩ := (ran h).mp hh
    obtain ⟨bij,ordh⟩ := mounted_order Z ((read _ _).mp fh).2
    exact aut_of_bij_l Z.1 (KP.exists_pair kp) bij ordh fun x y xy =>
      iff_of_false (proper Z (bij.1.1.input_mem_of_pairMember xy))
        (proper Z (bij.1.1.output_mem_of_pairMember xy))
  intro f₁ f₂ f₃ h₁ h₂ h₃ a b c comp x y u xy yu
  obtain ⟨hf,one⟩ := (read _ _).mp a
  obtain_dep ⟨n,_,fp⟩ := (fam f₁).mp hf
  exact mounted_comp Z ord hd top names enum onto prodX id pool step reg one
    ((read _ _).mp b).2 ((read _ _).mp c).2 (point_composite Z prodX fp.1.1.1 comp) xy yu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
