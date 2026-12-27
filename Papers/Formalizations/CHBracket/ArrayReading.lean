import Formalizations.CHBracket.ArrayColors

/-!
# Internal finite simultaneous reading

Pass through all ordered pairs of histories at a level. At each
step the previous decisions persist on the whole stronger array.
The induction is in the model, with no external finiteness required.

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

set_predicate Reads_d / arrayReads_m (α H J F D) in S :=
  ⟪∀ x p y q, rd_entry0_sat_l(x,p,F) → rd_entry0_sat_l(y,q,F) →
    rd_entry0_sat_l(x,y,D) → arrayDiffer_sat_l(J,α,x,y) → ∃ a, arrayPaint_sat_l(H,p,q,a)⟫

set_predicate Ready_d / arrayReady_m (α H J F) in S :=
  ⟪∀ x p y q, rd_entry0_sat_l(x,p,F) → rd_entry0_sat_l(y,q,F) →
    arrayDiffer_sat_l(J,α,x,y) → ∃ a, arrayPaint_sat_l(H,p,q,a)⟫

set_predicate Readable_d / arrayReadable_m (k B R L Q X J F α H D) in S :=
  ⟪∃ G, arraySync_sat_l(k,B,R,L,Q,X,J,G) ∧ arrayImproves_sat_l(R,F,G) ∧
    Reads_d(α,H,J,G,D)⟫

theorem retain (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (h : Sync τ X J F)
    (g : Sync τ X J G) (l : Improves π F G) (v : Reads_d (S := S) τ.α H J F D) :
    Reads_d (S := S) τ.α H J G D := by
  intro x p y q xp yq b ne
  obtain ⟨r,xr⟩ := below h (site g xp)
  obtain ⟨s,ys⟩ := below h (site g yq)
  obtain ⟨a,t⟩ := v _ _ _ _ xr ys b ne
  exact ⟨a,downward π.z sq e t (live g xp) (live g yq) (l _ _ _ xr xp) (l _ _ _ ys yq)⟩

theorem read_insert (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (axes : Axes τ X J) (h : Sync τ X J F)
    (v : Reads_d (S := S) τ.α H J F D)
    (add : ∀ r, S.mem r E ↔ S.mem r D ∨ r = z) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧ Reads_d (S := S) τ.α H J G E := by
  by_cases c : ∃ x y, S.mem x X ∧ S.mem y X ∧ KPair_d S z x y ∧ Differ_d (S := S) J τ.α x y
  · obtain ⟨x,y,m,n,j,b⟩ := c
    obtain ⟨G,g,l,a,t⟩ := decide_pair sq e axes h m n b
    refine ⟨G,g,l,?_⟩
    rintro x' p y' q u w' ⟨r,k,i⟩ ne
    rcases (add _).mp i with rD|rfl
    · exact retain sq e h g l v _ _ _ _ u w' ⟨_,k,rD⟩ ne
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ j k
    exact ⟨a,t _ _ u w'⟩
  refine ⟨F,h,unchanged h,?_⟩
  rintro x p y q u w' ⟨r,k,i⟩ ne
  rcases (add _).mp i with rD|rfl
  · exact v _ _ _ _ u w' ⟨_,k,rD⟩ ne
  exact (c ⟨_,_,site h u,site h w',k,ne⟩).elim

theorem read_list (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (axes : Axes τ X J) (h : Sync τ X J F)
    (fin : Finite_d (pairing π.z) w D) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧ Reads_d (S := S) τ.α H J G D := by
  let k := π.k
  let B₀ := π.B
  let R := π.R
  let L := π.L
  let Q := τ.Q
  let α := τ.α
  let ρ := ((((((((((Definable.nilEnv k).push k).push B₀).push R).push L).push Q).push X).push J).push F).push α).push H
  let φ : UnarySchema 10 := {
    code := closedₛ arrayReadable_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read A : φ.denote ρ A ↔ Readable_d (S := S) k B₀ R L Q X J F α H A :=
    readₛ arrayReadable_sat_l π.z.1 (ρ.push A) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read D).mp
  refine ZF.finite_ind_l (pairing π.z) (ZFC.models_zf_l π.z) hw φ ρ ?_ ?_ D fin
  · intro O o
    exact (read _).mpr ⟨F,h,unchanged h,fun _ _ _ _ _ _ ⟨_,_,m⟩ => (o _ m).elim⟩
  intro A z C _ ih add
  obtain ⟨G,g,l,v⟩ := (read A).mp ih
  obtain ⟨T,t,o,u⟩ := read_insert sq e axes g v add
  exact (read _).mpr ⟨T,t,improvements h g t l o,u⟩

theorem read_level (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (axes : Axes τ X J) (h : Sync τ X J F)
    (fin : Finite_d (pairing π.z) w X) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧ Ready_d (S := S) τ.α H J G := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨D,t⟩ := KP.kprod_exists_l (ZF.modelsKP zf') X X
  obtain ⟨G,g,l,u⟩ := read_list hw sq e axes h (ZF.finite_product_l (pairing π.z) zf' hw fin fin t)
  refine ⟨G,g,l,?_⟩
  intro x p y q xp yq ne
  obtain ⟨z,c⟩ := (pairing π.z).total x y
  exact u _ _ _ _ xp yq ⟨_,c,(t _).mpr ⟨_,site g xp,_,site g yq,c⟩⟩ ne

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
