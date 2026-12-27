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

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

open HistoryBlock Family
variable {M} {η : OmegaOne}

variable [M.Prepared] [M.Replacements] [M.Levels]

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
  bounded : ∃ D, Covered D ∧ ∀ j > η, G.Placed D (w.post j)

variable [M.Arrays] [M.Basic] [M.Requests]

theorem pre {p : Past η G.Move} (old : ∀ i : Iio η, G.Valid i.val (CHBracket.earlier p i) (p i)) :
    ∃ D, Covered D ∧ ⊥ ∈ D ∧ ∀ j ≥ η,
      ∃ W : G.Pre, Ready j (G.history p j) (G.starts j) W ∧ G.Shielded D W := by
  have : Countable (Iio η) := (pred_countable η).to_subtype
  choose C c k using fun i => (old i).bounded
  obtain ⟨B,b,u⟩ := bounded_goals G.p G.goals G.dense
  let D : Set M.W := range M.diag ∪ (B ∪ ⋃ i, C i)
  have diag : range M.diag ⊆ D := subset_union_left
  have zero : (⊥ : M.W) ∈ D := diag (mem_range_self ⊥)
  refine ⟨D,covered_diag.union (b.union (covered_union C c)),zero,fun j le => ?_⟩
  have lt (i : Iio η) := (mem_Iio.mp i.property).trans_le le
  have bounds : EarlierWithin (tailSpec diag) (G.history p j) := by
    intro i t ht
    exact controlled_tail diag ((k i j (lt i) _ ht).enlarge
      ((subset_iUnion C i).trans (subset_union_right.trans subset_union_right)))
  have fixed (a) (l : a ≤ G.p.base) :
      ∃ q : M.Star, q.base ≤ a ∧ G.starts j q ∧ Within (tailSpec diag) q := by
    obtain ⟨q,e,y,d⟩ := u j a l
    exact ⟨q,e,y,controlled_tail diag (d.enlarge (subset_union_left.trans subset_union_right))⟩
  obtain ⟨W,h,r⟩ := HistoryBlock.prepare le
    (fun i t ht => ((old i).update j (lt i)).2 t ht |>.2)
    (G.starts_down j) bounds fixed
    (fun i t ht => (((old i).update j (lt i)).2 t ht).1)
  exact ⟨W,h,fun t m => ⟨controlled_join diag (r t m).1,(r t m).2⟩⟩

variable [HasHulls κ] [M.Signals] [M.EdgeMap] [M.Logic] [M.FiniteLists] [M.Codes]

theorem stage (η : OmegaOne) (p : Past η G.Move)
    (old : ∀ i : Iio η, G.Valid i.val (CHBracket.earlier p i) (p i)) : ∃ w, G.Valid η p w := by
  obtain ⟨D,c,z,u⟩ := G.pre old
  obtain ⟨A,ha,_⟩ := u η le_rfl
  choose W ready shield using fun j : Ioi η => u j.val (mem_Ioi.mp j.property).le
  have size : #(Ioi η) < κ :=
    (mk_subtype_le _).trans_lt ((mk_ord_toType ℵ₁).trans_lt M.large)
  obtain ⟨many,E,s,solve⟩ := G.lots size W c z shield fun j t ht => (ready j t ht).1.1
  obtain ⟨v,hit,link,e⟩ := G.reflect ha (fun i => (p i).vertex)
    (fun i => ((old i).update η i.property).1) many
  have after (j : OmegaOne) : ∃ t : G.Post, η < j → G.Placed E t ∧ G.answersAll v t ∧
      ∀ r ∈ t.parts, G.starts j r ∧ StageOK j (G.history p j) r True := by
    by_cases l : η < j
    · let a : Ioi η := ⟨j,l⟩
      obtain ⟨t,h⟩ := G.advance (ready a) hit (fun x m => e x m a) (solve a)
      exact ⟨t,fun _ => h⟩
    have ne : Nonempty G.Post := Block.one (t := G.p) rfl
    exact ⟨ne.some,fun h => (l h).elim⟩
  choose t w using after
  exact ⟨⟨v,t⟩,hit,link,fun j l => (w j l).2,E,s,fun j l => (w j l).1⟩

theorem sequence : ∃ v : OmegaOne → G.V, (∀ η, G.attained η (v η)) ∧
    ∀ i j, i < j → G.linked (v i) (v j) := by
  have v : Nonempty G.V := Block.one (t := (G.p.base,⊥)) rfl
  have t : Nonempty G.Post := Block.one (t := G.p) rfl
  have : Nonempty G.Move := ⟨⟨v.some,fun _ => t.some⟩⟩
  obtain ⟨f,h⟩ := select_history G.Valid G.stage
  exact ⟨fun i => (f i).vertex,fun i => (h i).hit,
    fun i j l => (h j).link ⟨i,l⟩⟩

end Game
end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
