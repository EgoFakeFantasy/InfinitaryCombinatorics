import Formalizations.CHBracket.ArraySuccessor

/-!
# A full internally indexed reading tree

An internal recursion organizes the finite product decisions into a
tree. The resulting schedule is a single graph on the model's omega,
even when the model is externally ill-founded.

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

theorem build (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (ea : g₀.Active τ.α) (book : π.Book w U)
    (fair : Fair (S := S) w D) (hp : S.mem p τ.Q) :
    ∃ T, Series τ g₀ H p U D w T := by
  let I₀ := pairing π.z
  let k := π.k
  let B₀ := π.B
  let R := π.R
  let L := π.L
  let Q := τ.Q
  let α := τ.α
  let E := g₀.E
  let M := g₀.M
  let ρ := ((((((((((((Definable.nilEnv k).push k).push B₀).push R).push L).push Q).push α).push E).push M).push H).push p).push U).push D
  let φ : BinarySchema 12 := {
    code := closedₛ arrayContinue_m (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read T y : φ.denote ρ T y ↔ Continue_d I₀ k B₀ R L Q α E M H p U D T y :=
    readₛ arrayContinue_sat_l I₀ π.z.1 ((ρ.push T).push y) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  obtain ⟨T,d,h,u⟩ := Characteristics.Towers.build π.z hw ow (Row τ g₀ H p)
    (Link τ g₀ U D) φ ρ read (fun _ _ hm v x y =>
      Series.next ⟨v.1,v.2,x,y⟩ hw sq e ea book fair hp hm)
  exact ⟨T,d.1,d.2,h,u⟩

set_predicate Occurs_d / arrayOccurs_m (T r i) in S :=
  ⟪∃ n J F, arrayAt_sat_l(T,n,J,F) ∧ rd_entry0_sat_l(r,i,J)⟫

namespace Series
variable (v₀ : Series τ g₀ H p U D w T)
include v₀

theorem seen (ow : S.IsOrdinal w) (o : Occurs_d (S := S) T r i) :
    S.mem r w ∧ g₀.Active i ∧ ¬ S.mem i τ.α := by
  obtain ⟨n,J,F,a,e⟩ := o
  have s := (v₀.layer a).1
  have b := coords π.z s.1 e
  exact ⟨(ow.transitive _ (v₀.index a) _ b.1),b.2,s.2 _ _ e⟩

theorem earlier (ow : S.IsOrdinal w) (a : At_d (S := S) T n J F)
    (o : Occurs_d (S := S) T r i) (rn : S.mem r n) : Rd_entry_d r i J := by
  obtain ⟨m,K,G,b,e⟩ := o
  rcases ow.compare_eq_l π.z.1 (v₀.index a) (v₀.index b) with rfl|nm|mn
  · obtain ⟨rfl,_⟩ := v₀.eq a b
    exact e
  · obtain ⟨j,_,c⟩ := (v₀.layer a).1.1.2.1 _ rn
    have f := (v₀.between a b nm).1.1 _ _ c
    obtain rfl := fixed π.z (v₀.layer b).1.1 f e
    exact c
  exact (v₀.between b a mn).1.1 _ _ e

theorem occurs (hw : S.IsOmega w) (hr : S.mem r w) :
    ∃ i, Occurs_d (S := S) T r i := by
  obtain ⟨n,sc,hn⟩ := hw.1.2 _ hr
  obtain ⟨J,F,a⟩ := v₀.get hn
  obtain ⟨i,_,e⟩ := (v₀.layer a).1.1.2.1 _ sc.predecessor_mem
  exact ⟨i,n,J,F,a,e⟩

theorem schedule (hw : S.IsOmega w) :
    ∃ K, Schedule τ g₀ w K ∧ ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  obtain ⟨X,c⟩ := KP.kprod_exists_l kp' w g₀.E
  obtainₛ K,u := ⟪z ∈ X | ∃ r i, kpair0_sat_l(z,r,i) ∧ arrayOccurs_sat_l(T,r,i)⟫
  have b : Table w g₀.E K (Occurs_d (S := S) T) := cut_table kp' c u
  have t : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i := by
    exact fun _ _ => (b.2 _ _).trans ⟨fun h => h.2.2,fun h =>
      ⟨(v₀.seen ow h).1,(v₀.seen ow h).2.1,h⟩⟩
  refine ⟨K,⟨b.graph ?_ ?_,fun _ _ e => (v₀.seen ow ((t _ _).mp e)).2.2⟩,t⟩
  · intro r m
    obtain ⟨i,h⟩ := v₀.occurs hw m
    exact ⟨_,(v₀.seen ow h).2.1,h⟩
  intro r m i _ j _ x y
  obtain ⟨n,sc,hn⟩ := hw.1.2 _ m
  obtain ⟨J,F,a⟩ := v₀.get hn
  exact fixed π.z (v₀.layer a).1.1 (v₀.earlier ow a x sc.predecessor_mem)
    (v₀.earlier ow a y sc.predecessor_mem)

end Series
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
