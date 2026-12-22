import Formalizations.UniversalNull.StateSquares
import Formalizations.UniversalNull.FaRestriction

/-! Restrict a square on the ambient algebras to any two corresponding path endpoints. A state over the source endpoint must first extend to the whole source. -/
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
open Forest Insertion Samples
variable {D' V' b' C' S' c' U' R' g' h' f' I' : M.Domain}
variable (od : Cond_order_d M D V D) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (oc : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (ou : Cond_order_d M U R U)
    (pr : Projection_d pairs C S D V f) (pg : Projection_d pairs U R C S g)
    (ph : Projection_d pairs U R D V h) (comp : Composite_d M g f h)
    (sec : Section_d pairs U R C S g I)
    (od' : Cond_order_d M D' V' D') (hb' : M.mem b' D') (top' : ∀ p, M.mem p D' → ent p b' V')
    (oc' : Cond_order_d M C' S' C') (ou' : Cond_order_d M U' R' U')
    (pr' : Projection_d pairs C' S' D' V' f') (pg' : Projection_d pairs U' R' C' S' g')
    (ph' : Projection_d pairs U' R' D' V' h') (comp' : Composite_d M g' f' h')
    (sec' : Section_d pairs U' R' C' S' g' I')
    (bottom : Projection_d pairs D' V' D V p) (low : Section_d pairs D' V' D V p L)
    (ambient : StateSquare_d M w D V b U R h D' V' b' U' R' h' L K)

include Z in
theoremₛ identity_section (D V : M.Domain) :
    ∃ A, Projection_d pairs D V D V A ∧ Section_d pairs D V D V A A ∧
      ∀ i j, ent i j A ↔ M.mem i D ∧ j = i := by
  obtainₛ A,ff,rule := ⟪i ∈ D ↦ j ∈ D | j = i⟫ using pairs
  have pi : Projection_d pairs D V D V A := by
    refine ⟨ff,?_,?_,?_⟩
    · exact fun x hx => ⟨x,hx,(rule _ _).mpr ⟨hx,rfl⟩⟩
    · intro i j x y ix jy ij
      rwa [((rule _ _).mp ix).2,((rule _ _).mp jy).2]
    intro i x ix y hy yx
    exact ⟨y,hy,((rule _ _).mp ix).2 ▸ yx,(rule _ _).mpr ⟨hy,rfl⟩⟩
  have si : Section_d pairs D V D V A A := by
    refine ⟨pi.1,fun i j ij => ?_,?_⟩
    · obtain ⟨hi,rfl⟩ := (rule _ _).mp ij
      exact ij
    intro i j x y ij xy
    rw [((rule _ _).mp ij).2,((rule _ _).mp xy).2]
  exact ⟨A,pi,si,rule⟩

include hw od hb top oc hc high ou pr pg ph comp sec od' hb' top' oc' pr' pg' comp'
  sec' bottom low ambient in
theoremₛ path_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (over : Fa_d pairs w C S c U R g) (fj : fn J C C')
    (move : ∀ x y a, ent x y I → ent y a K → ∃ t, ent x t J ∧ ent t a I')
    (fk : fn K U U') :
    StateSquare_d M w D V b C S f D' V' b' C' S' f' L J := by
  obtain_dep ⟨A,pi,si,rule⟩ := identity_section Z D V
  have up := lift_square Z hw od oc pr hb top ou pg ph comp sec hc high enum onto rule over
  have same : Composite_d M A L L := by
    intro i j
    constructor
    · exact fun ij => ⟨i,(rule _ _).mpr ⟨low.1.input_mem_of_pairMember ij,rfl⟩,ij⟩
    rintro ⟨t,it,tj⟩
    exact ((rule _ _).mp it).2 ▸ tj
  obtainₛ B,_fb,read := ⟪K ∘ I⟫ via sec.1, fk
  have through : Composite_d M I K B := fun x y =>
    (read _ _).trans ⟨And.right,fun v => ⟨sec.1.input_mem_of_pairMember v.choose_spec.1,v⟩⟩
  have along : Composite_d M J I' B := by
    intro x a
    refine (through _ _).trans ⟨?_,?_⟩
    · exact fun ⟨y,xy,ya⟩ => move _ _ _ xy ya
    rintro ⟨t,xt,ta⟩
    obtain_dep ⟨y,hy,xy⟩ := sec.1.2.2 _ (fj.input_mem_of_pairMember xt)
    obtain_dep ⟨s,_,ys⟩ := fk.2.2 _ hy
    obtain_dep ⟨l,xl,ls⟩ := move _ _ _ xy ys
    obtain rfl := fj.1.2 _ _ _ xt xl
    obtain rfl := sec'.1.1.2 _ _ _ ta ls
    exact ⟨y,xy,ys⟩
  have full := square_chain Z hw od hb top od pi si hb top enum onto
    od' bottom low hb' top' up ambient same through
  exact shrink_square Z od' oc' pr' hb' top' pg' comp' sec' enum onto fj along full

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
