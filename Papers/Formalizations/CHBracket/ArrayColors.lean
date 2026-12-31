import Formalizations.CHBracket.ArrayPairs
import Formalizations.CHBracket.QuotientActual

/-!
# Decisions on product rectangles

Read a cell of the partition on an ordered pair. Descending in
both coordinates preserves the cell, hence also membership in any
regular open sum containing its color.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Paint_d / arrayPaint_m (H p q a) in S :=
  ⟪∃ U z, rd_entry0_sat_l(a,U,H) ∧ kpair0_sat_l(z,p,q) ∧ z ∈ U⟫

theorem hue (e : Partition_d (S := S) d B V H) (t : Paint_d (S := S) H p q a) :
    S.mem a d := by
  obtain ⟨_,_,u,_⟩ := t
  exact (e.2.2.1 _ _ u).1

theorem single (Z : S.Models ZFC) (e : Partition_d (S := S) d B V H)
    (t : Paint_d (S := S) H p q a) (r : Paint_d (S := S) H p q b) : a = b := by
  obtain ⟨_,_,u,z,m⟩ := t
  obtain ⟨_,_,v,l,n⟩ := r
  obtain rfl := kpair_unique_l _ Z.1 z l
  exact e.2.2.2.1 _ _ _ _ _ u v m n

theorem downward (Z : S.Models ZFC) (sq : Square (S := S) Q R B V)
    (e : Partition_d (S := S) d B V H) (t : Paint_d (S := S) H p q a)
    (hu : S.mem u Q) (hv : S.mem v Q) (l : Rd_entry_d u p R) (m : Rd_entry_d v q R) :
    Paint_d (S := S) H u v a := by
  obtain ⟨U,z,c,k,h⟩ := t
  obtain ⟨r,r'⟩ := (pairing Z).total u v
  have op := (e.2.2.1 _ _ c).2
  have rb := (sq.pairs _).mpr ⟨_,hu,_,hv,r'⟩
  exact ⟨_,_,c,r',op.2.1 _ h _ rb ((sq.le rb (op.1 _ h) r' k).mpr ⟨l,m⟩)⟩

theorem in_sum (Z : S.Models ZFC) (sq : Square (S := S) Q R B V)
    (e : Partition_d (S := S) d B V H) (j : Independent.Join_d (S := S) B V H K W)
    (t : Paint_d (S := S) H p q a) (m : S.mem a K) (z : KPair_d S r p q) : S.mem r W := by
  obtain ⟨U,_,c,k,h⟩ := t
  obtain rfl := kpair_unique_l _ Z.1 k z
  have op := (e.2.2.1 _ _ c).2
  exact (j _).mpr ⟨op.1 _ h,fun _ f l =>
    ⟨_,f,(sq.poset Z).1 _ f,_,m,_,c,op.2.1 _ h _ f l⟩⟩

theorem choose_cell (Z : S.Models ZFC) (sq : Square (S := S) Q R B V)
    (e : Partition_d (S := S) d B V H) (hp : S.mem p Q) (hq : S.mem q Q) :
    ∃ u v a, S.mem u Q ∧ S.mem v Q ∧ Rd_entry_d u p R ∧ Rd_entry_d v q R ∧
      Paint_d (S := S) H u v a := by
  obtain ⟨z,k⟩ := (pairing Z).total p q
  have h := (sq.pairs _).mpr ⟨_,hp,_,hq,k⟩
  obtain ⟨r,t,l,a,U,c,m⟩ := e.2.2.2.2 _ h
  obtain ⟨u,i,v,j,o⟩ := (sq.pairs _).mp t
  have b := (sq.le t h o k).mp l
  exact ⟨u,v,a,i,j,b.1,b.2,U,r,c,o,m⟩

theorem decide_pair (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (axes : Axes τ X J) (h : Sync τ X J F)
    (mx : S.mem x X) (my : S.mem y X) (ne : Differ_d (S := S) J τ.α x y) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧
      ∃ a, ∀ u v, Rd_entry_d x u G → Rd_entry_d y v G → Paint_d (S := S) H u v a := by
  obtain ⟨p,xp⟩ := below h mx
  obtain ⟨q,yq⟩ := below h my
  obtain ⟨r,s,a,hr,hs,rp,sq',t⟩ := choose_cell π.z sq e (live h xp) (live h yq)
  obtain ⟨G,k,l,w'⟩ := refine_pair axes h xp yq ne hr hs rp sq'
  exact ⟨G,k,l,a,fun _ _ i j => downward π.z sq e t (live k i) (live k j)
    (w' _ _ i j).1 (w' _ _ i j).2⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
