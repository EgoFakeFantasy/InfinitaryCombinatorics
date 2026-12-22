import Formalizations.UniversalNull.ProductCuts

/-! A single top product works for every retained intermediate algebra above its base. At the bottom cut it gives exactly the second column. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable {B₀ R₀ A₀ T₀ Φ Ψ B₁ B₂ : M.Domain}
variable (base : Cba_d pairs K R₀ o) (left : Old_d pairs K R₀ o B₀)
    (mid : Old_d pairs K R₀ o B₁) (sub : M.MemberSubset B₀ B₁)
variable (src : OrderPair_d pairs R₀ o B₀ K U T c H R u r)
    (oa : Cond_order_d M A S A)
    (other : Projection_d pairs A S U T q) (offer : Section_d pairs A S U T q m)
    (grid : Grid_d M H R A S r q D V)
    (pr : Projection_d pairs D V H R j)
    (fst : ∀ x h, ent x h j ↔ M.mem x D ∧ ∃ a, KPair_d M x h a)
    (snd : ∀ x a, ent x a l ↔ M.mem x D ∧ ∃ h, KPair_d M x h a)
    (alg : Cba_d pairs A₀ T₀ z) (ro : Regular_d M D V A₀ T₀ z)
    (col : ColumnMap_d pairs K R₀ o A₀ T₀ z j Φ)
    (hom : Cbh_d pairs K R₀ o A₀ T₀ z Φ)

include Z other grid snd in
theoremₛ grid_base (cut : ProductCut_d M D A₀ r Q) : Image_d M A₀ l Q := by
  obtain_dep ⟨n,d,img⟩ := cut
  have hit x a v (xa : ent x a l) (av : ent a v q) i (ia : KPair_d M i v a) : ent x i n := by
    obtain_dep ⟨hx,h,xh⟩ := (snd _ _).mp xa
    obtain_dep ⟨k,_,b,_,xk,u,ku,bu⟩ := (grid.1 _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xh xk
    obtain rfl := other.1.1.2 _ _ _ av bu
    exact (d _ _).mpr ⟨hx,h,a,v,xh,ku,ia⟩
  intro y
  refine (img _).trans (and_congr_right fun _ => ⟨?_,?_⟩)
  · intro sat x t a xa ta xy
    obtain_dep ⟨hx,h,xh⟩ := (snd _ _).mp xa
    obtain_dep ⟨k,_,b,hb,xk,_⟩ := (grid.1 _).mp hx
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M xh xk
    obtain_dep ⟨v,_,av⟩ := other.1.2.2 _ hb
    obtain_dep ⟨i,ia⟩ := (pairs).total v a
    exact sat _ _ _ (hit _ _ _ xa av _ ia) (hit _ _ _ ta av _ ia) xy
  intro sat x t i xi ti xy
  obtain_dep ⟨hx,h,a,v,xh,_,ia⟩ := (d _ _).mp xi
  obtain_dep ⟨ht,k,b,u,tk,_,ib⟩ := (d _ _).mp ti
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ia ib
  exact sat _ _ _ ((snd _ _).mpr ⟨hx,_,xh⟩) ((snd _ _).mpr ⟨ht,_,tk⟩) xy

include base left alg hom in
theoremₛ path_lands (live : ∃ p, M.mem p K ∧ p ≠ o) (old : Old_d pairs A₀ T₀ z Q)
    (dest : ∃ p, M.mem p A₀ ∧ p ≠ z) (path : PathMap_d pairs w R₀ o B₀ K T₀ z Q A₀ Φ)
    (xy : ent x y Φ) (hx : M.mem x B₀) : M.mem y Q := by
  by_cases eq : x = o
  · subst x
    obtain rfl := hom.function.1.2 _ _ _ xy hom.zero
    exact (closed_algebra Z alg old).bot_mem
  obtain_dep ⟨_,_,_,_,_,_,_,a⟩ := order_pair Z base left (whole_old Z K R₀ o) left.1 live
  obtain_dep ⟨_,_,_,_,_,_,_,b⟩ := order_pair Z alg old (whole_old Z A₀ T₀ z) old.1 dest
  obtain_dep ⟨L,_,l,_,f,_⟩ := path _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b
  obtain_dep ⟨_,_,s⟩ := f.2.2.2.2.2.1
  exact ((b.1.1.1 _).mp (s.1.output_mem_of_pairMember
    ((l _ _).mpr ⟨(a.1.1.1 _).mpr ⟨hx,eq⟩,xy⟩))).1

include hw base left mid sub src oa other offer grid pr fst alg ro col hom in
theoremₛ grid_family (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    ∃ Q, Old_d pairs A₀ T₀ z Q ∧ Multiplied_d pairs K R₀ o D A₀ B₁ Q ∧
      (∀ x y, ent x y Φ → M.mem x B₁ → M.mem y Q) ∧
      PathMap_d pairs w R₀ o B₁ K T₀ z Q A₀ Φ ∧
      (PricesOver_d pairs w R₀ o B₁ K → PricesOver_d pairs w T₀ z Q A₀) := by
  have live : ∃ p, M.mem p K ∧ p ≠ o := ⟨u,(src.2.1.1.1 _).mp src.2.1.2.2.1⟩
  obtain_dep ⟨B,J,b,pos⟩ := positive_carrier Z base mid live
  obtain_dep ⟨p,d⟩ := cut_adjoint Z base mid (whole_old Z K R₀ o) mid.1 pos src.2.1
  obtain_dep ⟨g,e⟩ := cut_adjoint Z base left mid sub src.1 pos
  have comp := cut_adjoint_compose Z src.1 e d src.2.2 (closed_algebra Z base left)
  have one : OrderPair_d pairs R₀ o B₁ K B J b H R u p := ⟨pos,src.2.1,d⟩
  obtain_dep ⟨Q,old,mul,path⟩ :=
    grid_cut Z hw base mid one oa e.1 other offer src.2.2.1 comp grid pr fst alg ro col hom enum onto
  obtain_dep ⟨v,hv,uv⟩ := hom.function.2.2 _ ((src.2.1.1.1 _).mp src.2.1.2.2.1).1
  have dest : ∃ p, M.mem p A₀ ∧ p ≠ z := ⟨v,hv,fun eq =>
    ((src.2.1.1.1 _).mp src.2.1.2.2.1).2 (col.1.2 _ _ _ (eq ▸ uv) hom.zero)⟩
  exact ⟨Q,old,⟨H,R,u,B,J,b,p,one,mul⟩,
    fun _ _ => path_lands Z base mid alg hom live old dest path,path,
    prices_forward Z base mid (whole_old Z K R₀ o) mid.1 alg old
      (whole_old Z A₀ T₀ z) enum onto live path⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
