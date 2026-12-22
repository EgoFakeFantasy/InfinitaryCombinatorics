import Formalizations.UniversalNull.ChangeAccuracy

/-! An old clopen inside a new open set has a clopen image with the exact old pullback. Its expansion stays inside the transferred open image. -/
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
open Forest Insertion RandomInput Prefix Support
variable {Ω : M.Domain}
variable (small : fin Ω) (cart : prod X w P) (fam : Family_d pairs w P X F)
    (left : CellRow_d pairs w P Ω Q) (right : CellRow_d pairs w P Ω O)
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "pairing" => kpair_interpretation_l N₀ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left Z')
local_alias "mem'" => image_member_l ι inj all
variable {P' h' l' O' U' V' Y' X' : N₀.Domain}
    (py' : N₀.IsPowerSetOf P' (ι w))
    (tw : Twin_d pairs w P h l) (both : Twin_d pairing (ι w) P' h' l')
    (ext : Extends_d N₀ (ι w) P' (ι h) h')
    (hi : M.mem i w) (hj : M.mem j w)
    (modulus : ∀ X Y, Clopen_d M w P X → Pre_d M P l X Y →
       Tiny_d pairs w j X → Tiny_d pairs w i Y)
variable (chart : PrefixChart_d pairs w P n a U h l A g)
    (img : Prefix.Slice_d pairing (ι w) P' (ι n) (ι a) O' U')
    (push : Pre_d N₀ P' l' U' V')

include hw py Z' inj all py' both ext chart img push in
theoremₛ change_trace (cx : Clopen_d M w P X) (ex : Expand_d N₀ (ι w) P' (ι X) X')
    (xo : N₀.MemberSubset X' O') :
    ∃ Y Y', Clopen_d M w P Y ∧ Pre_d M P g Y X ∧ Expand_d N₀ (ι w) P' (ι Y) Y' ∧
      N₀.MemberSubset Y' V' := by
  obtain_dep ⟨hn,_,adm,_,_,bij,rule⟩ := chart
  have law := checked_law Z Z' ι inj all hw py
  have dense := (law.2 P' py').1
  have old := check_twin Z Z' ι inj all adm.1
  have hin := (mem').mpr hn
  obtain ⟨cx',tx⟩ := expand_clopen Z' law.1 dense (check_clopen ι inj all cx) ex
  obtain_dep ⟨W',sl⟩ := Prefix.slice_exists Z' (ι w) P' (ι n) (ι a) X'
  obtain_dep ⟨Y',pre⟩ := pre_exists Z' P' l' W'
  have cw := Prefix.push_clopen Z' law.1 py' hin sl cx'
  have cy' := pre_clopen Z' both.2.1 both.2.2.2.2 cw pre
  obtain_dep ⟨Y,cy,ty⟩ := old_clopen Z Z' ι inj all hw law.1 py py' cy'
  have iff' x y (xy : ent x y g) : M.mem x X ↔ M.mem y Y := by
    obtain_dep ⟨hx,u,hu,xu,uy⟩ := (rule _ _).mp xy
    have hy := adm.1.1.output_mem_of_pairMember uy
    have xp := (mem').mpr hx
    have xu' := Prefix.check_attach Z Z' ι inj all hw hn xu
    have uy' := extends_entry Z' dense old.1 ext ((edge _ _ _).mp uy)
    have yu' := (both.2.2.1 _ _).mp uy'
    rw [← ty _ hy,read_pre Z' both.2.1 pre yu',← image_member_l ι inj all,← tx _ xp]
    constructor
    · intro xx
      exact (sl _).mpr ⟨dense.1 _ ((mem').mpr hu),ι x,xx,xu'⟩
    intro uw
    obtain_dep ⟨_,v,hv,vu⟩ := (sl _).mp uw
    have eq := Prefix.injective Z' law.1 py' (cx'.1 _ hv) (dense.1 _ xp) vu xu'
    exact eq ▸ hv
  refine ⟨Y,Y',cy,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨y,_,xy⟩ := bij.1.1.2.2 x (cx.1 _ hx)
      exact ⟨cx.1 _ hx,y,(iff' _ _ xy).mp hx,xy⟩
    rintro ⟨_,y,hy,xy⟩
    exact (iff' _ _ xy).mpr hy
  · apply expand_unique Z' law.1 dense cy'
    intro y
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := (all _ _).mp hy
      exact ⟨(mem').mpr (cy.1 _ hv),(ty v (cy.1 _ hv)).mpr hv⟩
    rintro ⟨hp,hy⟩
    obtain ⟨v,hv,rfl⟩ := (all _ _).mp hp
    exact (mem').mpr ((ty _ hv).mp hy)
  intro y hy
  obtain_dep ⟨yp,v,hv,yv⟩ := (pre _).mp hy
  obtain_dep ⟨vp,x,hx,xv⟩ := (sl _).mp hv
  exact (push _).mpr ⟨yp,v,(img _).mpr ⟨vp,x,xo _ hx,xv⟩,yv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
