import MorassCutReflection

/-! # Recovery inside a lower carrier

If a point of the visible set is generated over the large seed,
the same parameters and cut already produce it over the smaller
seed. The cut itself need not be named in the visible set.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Recovery_d / recoveryMorass_m (ω κ U B W s X i) in M using I :=
  ⟪∀ r, Seg_d(W,s,r) → ∀ q, Finite_d(ω,q) → Incl_d(q,U) → Incl_d(q,X) →
    ∀ H I, Hull_d(U,B,r,κ,q,q,H) → Hull_d(U,B,r,i,q,q,I) →
    ∀ z ∈ H, z ∈ X → z ∈ I⟫

theoremₛ Recovery_d.restrict (h : Recovery_d (pairs Z) ω κ U B W s X i)
    (seg : Seg_d W s r) :
    Recovery_d (pairs Z) ω κ U B W r X i :=
  fun _ g => h _ (seg.trans g)

theoremₛ Recovery_d.slice (h : Recovery_d (pairs Z) ω κ U B W s X i)
    (g : Generates_d (pairs Z) ω U B s κ p) (px : M.MemberSubset p X)
    (cut : Slice_d X U Y) (inside : Contains_d B s i p p Y)
    (src : Basis Z ω U B W s) : Hull_d U B s i p p Y := by
  have pu := g.2.2.1.2.1
  obtain ⟨I,t⟩ := src.hull (sub_comp inside.1 cut.right) pu pu
  refine ⟨cut.right,inside,?_⟩
  intro T c x xy
  exact t.2.2 _ c _ (h s (Seg_d.refl ..) p g.1 pu px U I g.2 t x
    (cut.right _ xy) (cut.left _ xy))

theoremₛ Recovery_d.factor (big : Recovery_d (pairs Z) ω κ U B W s Y i)
    (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k)
    (cp : Copies_d j A C) (ai : M.MemberSubset a i) :
    Recovery_d (pairs Z) ω κ U B W s A a ↔
      Recovery_d (pairs Z) ω i V D R t C a := by
  constructor
  · intro h v seg n fn' nv nc F G f g y yf yc
    obtain ⟨r,pr⟩ : ∃ r, Projects k W s R t r v := by
      rcases earlier_or_eq Z seg with old|rfl
      · obtain ⟨r,_,u⟩ := ctx.sy.lift Z old
        exact ⟨r,u⟩
      exact ⟨s,projects_all ..⟩
    obtain ⟨q,cn⟩ := copy_back Z ctx.sy.iso nv
    have qu := sub_comp (cn.left ctx.sy.iso) ctx.cut.right
    have qa := ((ctx.lift_copy cn).sub ctx.iso cp).mpr nc
    have src := ctx.src.cut pr.src.1
    obtain ⟨H,u⟩ := src.hull ctx.ku qu qu
    obtain ⟨J,l⟩ := src.hull (sub_comp ctx.seg ctx.ku) qu qu
    obtain ⟨I,d⟩ := src.hull (sub_comp (sub_comp ai ctx.seg) ctx.ku) qu qu
    obtain ⟨x,xj,xy⟩ := (ctx.project pr (sub_id _) cn l f).2 _ yf
    have xi := h r pr.src q (cn.finite_back Z ctx.src.hw ctx.sy.iso fn') qu qa H I u d x
      (l.seed_mono u ctx.seg _ xj) ((cp.at_edge ctx.iso xy).mpr yc)
    exact ((ctx.project pr ai cn d g).at_edge ctx.iso xy).mp xi
  intro h r seg q fq qu qa H I u d x xh xa
  obtain ⟨v,pr⟩ := ctx.sy.project Z seg
  have qx : M.MemberSubset q X := fun z m =>
    (ctx.cut z).mpr ⟨cp.left ctx.iso _ (qa _ m),qu _ m⟩
  obtain ⟨n,cn⟩ := copy_ex Z ctx.sy.iso qx
  obtain ⟨J,l⟩ := (ctx.src.cut seg.1).hull (sub_comp ctx.seg ctx.ku) qu qu
  have xj := big r seg q fq qu (sub_comp qa (cp.left ctx.iso)) H J u l x xh (cp.left ctx.iso _ xa)
  obtain ⟨F,b,f⟩ := ctx.image pr (sub_id _) cn l
  obtain ⟨G,c,g⟩ := ctx.image pr ai cn d
  obtain ⟨y,yf,xy⟩ := b.1 _ xj
  have nc := ((ctx.lift_copy cn).sub ctx.iso cp).mp qa
  exact (c.at_edge ctx.sy.iso xy).mpr
    (h v pr.dst n (cn.finite Z ctx.src.hw ctx.sy.iso fq) (cn.right ctx.sy.iso) nc
      F G f g y yf ((ctx.along xy cp).mp xa))

end InfinitaryCombinatorics.Jensen.Morass
