import Formalizations.CHBracket.ReflectRow

/-!
# An uncountable sequence of mixtures with all pair constraints

No single decreasing sequence is continued for uncountably many
steps. At each target ordinal the fusion stops exactly at that
ordinal. The one chosen vertex is shared by all the ongoing fusions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

open HistoryBlock Family
variable {M} {η : OmegaOne}

namespace Game
variable (G : Game M)

structure Move (G : Game M) where
  vertex : G.V
  post : OmegaOne → G.Post

def history (p : Past η G.Move) (j : OmegaOne) : Past η G.Post := fun i => (p i).post j

structure Valid (G : Game M) (η : OmegaOne) (p : Past η G.Move) (w : G.Move) : Prop where
  hit : G.attained η w.vertex
  link : ∀ i, G.linked (p i).vertex w.vertex
  update : ∀ j > η, G.answersAll w.vertex (w.post j) ∧
    ∀ r ∈ (w.post j).parts, G.starts j r ∧ StageOK j (G.history p j) r True

theorem pre {p : Past η G.Move} (old : ∀ i : Iio η, G.Valid i.val (CHBracket.earlier p i) (p i))
    (j : OmegaOne) (le : η ≤ j) : ∃ W : G.Pre, Ready j (G.history p j) (G.starts j) W := by
  have lt (i : Iio η) := (mem_Iio.mp i.property).trans_le le
  exact HistoryBlock.prepare le
    (fun i r hr => ((old i).update j (lt i)).2 r hr |>.2)
    (G.starts_down j) (G.dense j)
    (fun i r hr => (((old i).update j (lt i)).2 r hr).1)

theorem stage (η : OmegaOne) (p : Past η G.Move)
    (old : ∀ i : Iio η, G.Valid i.val (CHBracket.earlier p i) (p i)) : ∃ w, G.Valid η p w := by
  have preAll (j : OmegaOne) : ∃ W : G.Pre, η ≤ j →
      Ready j (G.history p j) (G.starts j) W := by
    by_cases l : η ≤ j
    · obtain ⟨W,e⟩ := G.pre old j l
      exact ⟨W,fun _ => e⟩
    have ne : Nonempty G.Pre := Block.one (t := (G.p,(∅,0))) rfl
    exact ⟨ne.some,fun e => (l e).elim⟩
  choose W hw using preAll
  let L (j : OmegaOne) (i : Stage κ) := η < j → G.eligible (W j) i
  have many (j) : ∀ᶠ i in M.U, L j i := by
    by_cases l : η < j
    · exact (G.lots (hw j l.le)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h => (l h).elim
  have size : #OmegaOne < κ := (mk_ord_toType ℵ₁).trans_lt M.large
  obtain ⟨v,hit,link,e⟩ := G.reflect (hw η le_rfl) (fun i => (p i).vertex)
    (fun i => ((old i).update η i.property).1) (M.meet size many)
  have after (j : OmegaOne) : ∃ t : G.Post, η < j → G.answersAll v t ∧
      ∀ r ∈ t.parts, G.starts j r ∧ StageOK j (G.history p j) r True := by
    by_cases l : η < j
    · obtain ⟨t,h⟩ := G.advance (hw j l.le) hit (fun x m => e x m j l)
      exact ⟨t,fun _ => h⟩
    have ne : Nonempty G.Post := Block.one (t := G.p) rfl
    exact ⟨ne.some,fun h => (l h).elim⟩
  choose t u using after
  exact ⟨⟨v,t⟩,hit,link,u⟩

theorem sequence : ∃ v : OmegaOne → G.V, (∀ η, G.attained η (v η)) ∧
    ∀ i j, i < j → G.linked (v i) (v j) := by
  have v : Nonempty G.V := Block.one (t := (G.p.base,⊥)) rfl
  have t : Nonempty G.Post := Block.one (t := G.p) rfl
  have : Nonempty G.Move := ⟨⟨v.some,fun _ => t.some⟩⟩
  obtain ⟨f,h⟩ := select_history G.Valid G.stage
  exact ⟨fun i => (f i).vertex,fun i => (h i).hit,
    fun i j l => (h j).link ⟨i,l⟩⟩

end Game
end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
