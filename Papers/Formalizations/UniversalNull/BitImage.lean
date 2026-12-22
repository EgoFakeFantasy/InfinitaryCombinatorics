import Formalizations.UniversalNull.VerticalOpen
import Formalizations.UniversalNull.TracePoint

/-! Every new clopen piece of the section has an old rectangular witness. Thus avoiding the old exceptional set bounds all new vertical tests. -/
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
open RandomInput Prefix
variable (random : Full_d pairs w P D V)
    {M' : Structure.{u}} (Z' : M'.Models ZFC) (ι : M.Domain → M'.Domain)
    (inj : Function.Injective ι) (all : ∀ x y, M'.mem y (ι x) ↔ ∃ t, M.mem t x ∧ ι t = y)
    (nat : M'.IsOmega (ι w)) {P' x' r' : M'.Domain} (py' : M'.IsPowerSetOf P' (ι w))
local_alias "tar" => kpair_interpretation_l M' Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "mem" => image_member_l ι inj all
local_alias "traceAt" => fun K => InTree_d M' (ι w) (ι K) x'
variable {O' X' Y' C' I' V' U' y' z' : M'.Domain}
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "vert" => VerticalOpen_d M' (ι w) P' (ι P) (ι f) (ι g) (ι U) x' O'

include Z Z' inj all

theoremₛ image_bit (b : BitRead_d M w f z x) : BitRead_d M' (ι w) (ι f) (ι z) (ι x) := by
  refine ⟨(image_subset_iff_l ι inj all).mpr b.1,?_⟩
  intro i j ij
  obtain_dep ⟨k,l,kl,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all ij
  exact (mem).trans ((b.2 k l kl).trans (mem).symm)

theoremₛ image_bit_split (split : BitSplit_d pairs w f g) : BitSplit_d tar (ι w) (ι f) (ι g) := by
  obtain ⟨ff,gg,apart,cov⟩ := split
  refine ⟨image_injection_l ι inj all ff,image_injection_l ι inj all gg,?_,?_⟩
  · intro i j k ik jk
    obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all ik
    obtain_dep ⟨c,d,cd,rfl,eq⟩ := image_entry_pull_l kp Z'.1 ι inj all jk
    exact apart a c b ab (inj eq ▸ cd)
  intro k hk
  obtain_dep ⟨l,hl,rfl⟩ := (all w k).mp hk
  rcases cov l hl with ⟨i,il⟩ | ⟨j,jl⟩
  · exact .inl ⟨ι i,(edge _ _ _).mp il⟩
  exact .inr ⟨ι j,(edge _ _ _).mp jl⟩

theoremₛ image_bit_exists (ff : fn f w w) (b : BitRead_d M' (ι w) (ι f) (ι z) x') :
    ∃ a, BitRead_d M w f z a ∧ ι a = x' := by
  obtain_dep ⟨a,ba⟩ := bit_read Z ff z
  have ff' : M'.IsSetFunctionFromTo tar (ι f) (ι w) (ι w) := image_function_l ι inj all ff
  exact ⟨a,ba,bit_unique Z' ff' (image_bit Z Z' ι inj all ba) b⟩

include hw py nat py'

theoremₛ clopen_section (pt : M'.mem x' P') (vo : vert)
    (cc : Clopen_d M' (ι w) P' C') (co : M'.MemberSubset C' O') :
    ∃ A X, RectBelow_d M w P f g U A X ∧
      (∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι A) n x') ∧
      ∀ y, M.mem y P → (M'.mem (ι y) C' ↔ M.mem y X) := by
  obtain_dep ⟨X,cx,tr⟩ := old_clopen Z Z' ι inj all hw nat py py' cc
  obtain_dep ⟨m,hm,bound⟩ := uniform_depth Z' nat py' vo cc co
  obtain_dep ⟨n,hn,rfl⟩ := (all w m).mp hm
  have dense := ((checked_law Z Z' ι inj all hw py).2 P' py').1
  obtain_dep ⟨u,hu,xu⟩ := dense.2 x' pt (ι n) hm
  obtain_dep ⟨a,_,rfl⟩ := (all P u).mp hu
  obtain_dep ⟨A,cyl⟩ := tube Z P n a
  refine ⟨A,X,⟨clopen_tube hn cyl,cx,?_⟩,⟨ι n,hm,?_⟩,tr⟩
  · intro z hz b hb y hy ax ay
    have ab := (old_agree ι inj all).mpr ((cyl b).mp hb).2
    exact (mem).mp (bound _ ((tr y (cx.1 _ hy)).mpr hy) _ ((mem).mpr hz) _ _
      (image_bit Z Z' ι inj all ax) (image_bit Z Z' ι inj all ay)
      (link xu ab) (agree_self _ _))
  intro v hv xv
  obtain_dep ⟨b,hb,rfl⟩ := (all P v).mp hv
  exact (mem).mpr ((cyl b).mpr ⟨hb,(old_agree ι inj all).mp (link (CantorMass.flip xu) xv)⟩)

theoremₛ vertical_light (pt : M'.mem x' P') (vo : vert)
    (hr : M.mem r w) (high : HighSection_d pairs w P f g U r B)
    (avoid : ¬ ∃ n, M'.mem n (ι w) ∧ Inside_d M' (ι P) (ι B) n x') :
    Error_d tar (ι w) P' (ι r) O' := by
  obtain_dep ⟨H,wide,base⟩ := high
  refine ⟨vertical_open vo,?_⟩
  intro C' cc co
  obtain_dep ⟨A,X,rect,⟨n,hn,inside⟩,tr⟩ := clopen_section Z hw py Z' ι inj all nat py' pt vo cc co
  apply (check_tiny Z Z' ι inj all hw nat py rect.2.1.1 tr hr).mpr
  apply Classical.byContradiction
  intro large
  apply avoid
  refine ⟨n,hn,?_⟩
  intro a ha eq
  obtain_dep ⟨b,hb,rfl⟩ := (all P a).mp ha
  exact (mem).mpr ((base b).mpr ⟨hb,A,X,(mem).mp (inside _ ha eq),
    (wide X).mpr ⟨rect.2.1,large⟩,rect⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
