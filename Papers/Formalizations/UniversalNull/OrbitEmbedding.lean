import Formalizations.UniversalNull.ImageSpeed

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
open Support Insertion Compression
variable {Φ Ψ Λ : M.Domain} (src : BooleanZF.Cba_d pairs B T o) (dst : BooleanZF.Cba_d pairs A R z)
    (hom : BooleanZF.Cbh_d pairs B T o A R z F) (inj : ∀ x y t, ent x t F → ent y t F → x = y)
    (base : ∀ x, M.mem x d ↔ M.mem x B ∧ x ≠ o)
    (part : ∀ y, M.mem y E ↔ M.mem y Q ∧ y ≠ z)
    (im : ∀ y, M.mem y Q ↔ ∃ x, ent x y F)
variable (act : Action_d pairs B T G I) (big : Action_d pairs A R H U)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OrbitMap_d / orbitMap_m (G H F) in M using I₀ :=
  ⟪∀ x y, entry_sat_l(x,y,F) → ∀ v, moves_sat_l(H,y,v) ↔
    ∃ u, moves_sat_l(G,x,u) ∧ entry_sat_l(u,v,F)⟫

variable (orbit : OrbitMap_d pairs G H F)

include im orbit in
theoremₛ orbit_stable (hy : M.mem y Q) (move : Moves_d pairs H y v) : M.mem v Q := by
  obtain_dep ⟨x,xy⟩ := (im _).mp hy
  obtain_dep ⟨u,_,uv⟩ := (orbit _ _ xy v).mp move
  exact (im _).mpr ⟨u,uv⟩

include hom inj act big orbit in
theoremₛ orbit_fixed (xy : ent x y F) : M.mem x I ↔ M.mem y U := by
  have hx := hom.function.input_mem_of_pairMember xy
  have hy := hom.function.output_mem_of_pairMember xy
  refine ((act.2.2.2.2 _)).trans (Iff.trans ?_ (big.2.2.2.2 _).symm)
  constructor
  · rintro ⟨_,fix⟩
    refine ⟨hy,?_⟩
    intro h hh
    obtain_dep ⟨v,_,yv⟩ := (big.1 _ hh).1.1.1.2.2 _ hy
    obtain_dep ⟨u,⟨g,hg,xu⟩,uv⟩ := (orbit _ _ xy _).mp ⟨h,hh,yv⟩
    obtain rfl := (act.1 _ hg).1.1.1.1.2 _ _ _ (fix _ hg) xu
    exact hom.function.1.2 _ _ _ uv xy ▸ yv
  rintro ⟨_,fix⟩
  refine ⟨hx,?_⟩
  intro g hg
  obtain_dep ⟨u,hu,xu⟩ := (act.1 _ hg).1.1.1.2.2 _ hx
  obtain_dep ⟨v,_,uv⟩ := hom.function.2.2 _ hu
  obtain_dep ⟨h,hh,yv⟩ := (orbit _ _ xy _).mpr ⟨u,⟨g,hg,xu⟩,uv⟩
  obtain rfl := (big.1 _ hh).1.1.1.1.2 _ _ _ (fix _ hh) yv
  exact inj _ _ _ uv xy ▸ xu

include src dst hom inj base part im act big orbit in
theoremₛ equivariant_speed (lower : ∀ x, M.mem x I → x ≠ o → M.mem x W) :
    ∃ X, (∀ x, M.mem x Q → M.mem x U → x ≠ z → M.mem x X) ∧
      KeepsFast_d M w d T W E R X F := by
  obtainₛ X,cut := ⟪x ∈ E | x ∈ U⟫
  refine ⟨X,fun x hq hu ne => (cut x).mpr ⟨(part _).mpr ⟨hq,ne⟩,hu⟩,
    image_speed Z src dst hom inj base part im (fun _ h => ((cut _).mp h).1) ?_⟩
  intro x y xy hy
  obtain ⟨ye,yu⟩ := (cut _).mp hy
  refine lower _ ((orbit_fixed Z hom inj act big orbit xy).mpr yu) ?_
  rintro rfl
  exact ((part _).mp ye).2 (hom.function.1.2 _ _ _ xy hom.zero)

include orbit in
theoremₛ orbit_compose (later : OrbitMap_d pairs H L J)
    (comp : ∀ p q, ent p q K ↔ ∃ t, ent p t F ∧ ent t q J) : OrbitMap_d pairs G L K := by
  intro p q pq v
  obtain_dep ⟨t,pt,tq⟩ := (comp _ _).mp pq
  refine (later _ _ tq v).trans ⟨?_,?_⟩
  · rintro ⟨b,tb,bv⟩
    obtain_dep ⟨a,pa,ab⟩ := (orbit _ _ pt b).mp tb
    exact ⟨a,pa,(comp _ _).mpr ⟨b,ab,bv⟩⟩
  rintro ⟨a,pa,av⟩
  obtain_dep ⟨b,ab,bv⟩ := (comp _ _).mp av
  exact ⟨b,(orbit _ _ pt b).mpr ⟨a,pa,ab⟩,bv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
