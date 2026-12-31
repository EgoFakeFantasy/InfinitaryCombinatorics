import Formalizations.UniversalNull.CohenDensity
import Formalizations.UniversalNull.CohenGrid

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
open Forest Insertion
variable (pr : Ordinary_d pairs D V F J C S)
    (O : Cond_order_d M C S C)
    (pf : Projection_d pairs C S D V f) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (big : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (left : Image_d M A f B) (right : Image_d M A g U)
local_alias "openAt" => fun X => (big.1 X).mp
local_alias "leAt" => big.2.2
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "step" => alg.order.trans
local_alias "meet" => BooleanZF.Meet_d pairs A R
variable (rect : Birth.Product_d pairs A R z B U)
variable (oF : Cond_order_d M F J F)
    (strings : ∀ p, M.mem p F ↔ Fn_d pairs w w Y p)
    (ext : ∀ p q, ent p q J ↔ M.mem p F ∧ M.mem q F ∧ M.MemberSubset q p)

include pg big alg right oF strings ext in
theoremₛ slice_agree (sx : Slice_d pairs C S g J A R U a p x)
    (sy : Slice_d pairs C S g J A R U b q y)
    (hr : M.mem r A) (nr : r ≠ z) (rx : ent r x R) (ry : ent r y R)
    (ip : ent i u p) (iq : ent i v q) : u = v := by
  obtain_dep ⟨a',ha,ca,mx⟩ := sx
  obtain_dep ⟨b',hb,cb,my⟩ := sy
  have ra := (step) r x a' hr mx.1 ((right a').mp ha).1 rx ((bounds) mx).2
  have rb := (step) r y b' hr my.1 ((right b').mp hb).1 ry ((bounds) my).2
  obtain_dep ⟨c,cr⟩ := nonempty_open Z big nr
  obtain_dep ⟨t,m,tc,tm,mp⟩ := ca.2 c ((((leAt) r a').mp ra).2.2 c cr)
  have ob := (openAt) b' ((right b').mp hb).1
  have tb := ob.2.1 c t ((((openAt) r hr).1 c cr).1) tc ((((leAt) r b').mp rb).2.2 c cr)
  obtain_dep ⟨s,n,st,sn,nq⟩ := cb.2 t tb
  have nm := pg.2.2.1 s t n m sn tm st.2.2
  have np := oF.trans n m p ((ext n q).mp nq).1 ((ext m p).mp mp).1 ((ext m p).mp mp).2.1 nm mp
  obtain_dep ⟨t,kt,ht⟩ := ip
  obtain_dep ⟨l,kl,hl⟩ := iq
  exact ((strings n).mp ((ext n q).mp nq).1).1.1.2 i u v
    ⟨t,kt,((ext n p).mp np).2.2 t ht⟩ ⟨l,kl,((ext n q).mp nq).2.2 l hl⟩

include pr pg co big alg left right rect oF strings ext in
theoremₛ cohen_grid (top : ∀ x, M.mem x e ↔ M.mem x A ∧ x ≠ z)
    (low : ∀ x, M.mem x d ↔ M.mem x B ∧ x ≠ z) :
    ∃ L, CohenGrid_d M e d R F L := by
  obtainₛ I,pi := ⟪d × F⟫ using pairs
  obtainₛ N,join := ⟪I ∪ e⟫
  obtainₛ L,_gr,law := ⟪v,x ∈ N | ∃ a ∈ d, ∃ p ∈ F, kpair_sat_l(v,a,p) ∧
    slice_sat_l(C,S,g,J,A,R,U,a,p,x)⟫ using pairs
  have put (a p x : M.Domain) (ha : M.mem a d) (hp : M.mem p F) (hx : M.mem x e)
      (sx : Slice_d pairs C S g J A R U a p x) : Cell_d M e d F L a p x := by
    obtain_dep ⟨v,vp⟩ := (pairs).total a p
    exact ⟨hx,ha,hp,v,vp,(law v x).mpr ⟨(join v).mpr (.inl ((pi v).mpr ⟨a,ha,p,hp,vp⟩)),
      (join x).mpr (.inr hx),a,ha,p,hp,vp,sx⟩⟩
  have get (a p x : M.Domain) (cell : Cell_d M e d F L a p x) : Slice_d pairs C S g J A R U a p x := by
    obtain_dep ⟨v,vp,vx⟩ := cell.2.2.2
    obtain_dep ⟨_,_,a',_,p',_,vp',sx⟩ := (law v x).mp vx
    obtain_dep ⟨rfl,rfl⟩ := kpair_injective_l M vp vp'
    exact sx
  refine ⟨L,?_,?_,?_,?_⟩
  · intro u hu
    obtain_dep ⟨a,ha,na,p,hp,x,hx,nx,sx,xu⟩ := slice_dense Z pg big alg left right rect oF
      ((top u).mp hu).1 ((top u).mp hu).2
    exact ⟨a,p,x,put a p x ((low a).mpr ⟨ha,na⟩) hp ((top x).mpr ⟨hx,nx⟩) sx,xu⟩
  · intro a p x cell b hb
    exact slice_projection Z pr co big alg left right ((low a).mp cell.2.1).1
      ((low b).mp hb).1 (get a p x cell) cell.2.2.1
  · intro a p x cell b hb ba q hq pq
    obtain_dep ⟨y,hy,ny,sy,yx⟩ := slice_refine Z pg big alg left right rect oF
      ((low a).mp cell.2.1).1 ((low b).mp hb).1 ((low b).mp hb).2 ba hq
      ((ext q p).mpr ⟨hq,cell.2.2.1,pq⟩) (get a p x cell)
    exact ⟨y,put b q y hb hq ((top y).mpr ⟨hy,ny⟩) sy,yx⟩
  intro a p x cell b q y cell' r hr rx ry i u v ip iq
  exact slice_agree Z pg big alg right oF strings ext (get a p x cell) (get b q y cell')
    ((top r).mp hr).1 ((top r).mp hr).2 rx ry ip iq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
