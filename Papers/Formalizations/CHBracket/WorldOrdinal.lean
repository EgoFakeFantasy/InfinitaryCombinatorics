import Formalizations.CHBracket.WorldProduct

/-!
# The initial ordinal as an actual set

The entries of the initial ordinal enumerate the external index type
in increasing order. Graphs of functions are sets of Kuratowski pairs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}} {W : World} {n : ℕ}

def K (κ : Cardinal.{0}) : Z := κ.ord.toZFSet

def idx (i : Stage κ) : Z :=
  (Ordinal.typein (fun a b : Stage κ => a < b) i).toZFSet

theorem idx_lt (i j : Stage κ) : idx i ∈ idx j ↔ i < j :=
  Ordinal.toZFSet_mem_toZFSet_iff.trans (Ordinal.typein_lt_typein _)

theorem idx_inj : Function.Injective (idx (κ := κ)) :=
  Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)

theorem entry (i : Stage κ) : idx i ∈ K κ :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.typein_lt_self i)

theorem entries {x : Z} : x ∈ K κ ↔ ∃ i : Stage κ, idx i = x := by
  constructor
  · intro hx
    obtain ⟨a,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨i,t⟩ := Ordinal.typein_surj (fun a b : Stage κ => a < b)
      (l.trans_eq (Ordinal.type_toType κ.ord).symm)
    exact ⟨i,congrArg Ordinal.toZFSet t⟩
  rintro ⟨i,rfl⟩
  exact entry i

theorem below {x : Z} {i : Stage κ} : x ∈ idx i ↔ ∃ a : Iio i, idx a.val = x := by
  constructor
  · intro hx
    obtain ⟨a,rfl⟩ := entries.mp ((ZFSet.isOrdinal_toZFSet κ.ord).isTransitive.subset_of_mem
      (entry i) hx)
    exact ⟨⟨a,(idx_lt _ _).mp hx⟩,rfl⟩
  rintro ⟨a,rfl⟩
  exact (idx_lt _ _).mpr a.property

def seq (i : Stage κ) (f : Iio i → Z) : Z :=
  ZFSet.range fun a => ZFSet.pair (idx a.val) (f a)

theorem seq_iff {i : Stage κ} {f : Iio i → Z} {x : Z} {a : Iio i} :
    ZFSet.pair (idx a.val) x ∈ seq i f ↔ f a = x := by
  rw [seq,ZFSet.mem_range]
  simp only [ZFSet.pair_inj,idx_inj.eq_iff,Subtype.val_inj,exists_eq_left]

def graph (f : Stage κ → Stage κ) : Z :=
  ZFSet.range fun i => ZFSet.pair (idx i) (idx (f i))

theorem graph_iff {f : Stage κ → Stage κ} {i j : Stage κ} :
    ZFSet.pair (idx i) (idx j) ∈ graph f ↔ f i = j := by
  rw [graph,ZFSet.mem_range]
  simp only [ZFSet.pair_inj,idx_inj.eq_iff,exists_eq_left]

theorem World.graph_of (a : K κ ∈ W.U) (p : Test (n+2)) (ρ : Fin n → Z)
    (h : ∀ k, ρ k ∈ W.U) (f : Stage κ → Stage κ)
    (e : ∀ i j, p.eval W (Fin.cons (idx j) (Fin.cons (idx i) ρ)) ↔ f i = j) :
    graph f ∈ W.U := by
  refine World.relation a a p ρ h ?_
  intro z
  rw [graph,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,entry i,_,entry (f i),rfl,(e _ _).mpr rfl⟩
  · rintro ⟨x,hx,y,hy,rfl,hv⟩
    obtain ⟨i,rfl⟩ := entries.mp hx
    obtain ⟨j,rfl⟩ := entries.mp hy
    exact ⟨i,by rw [(e i j).mp hv]⟩

theorem World.section_of (a : K κ ∈ W.U) (p : Test (n+1)) (ρ : Fin n → Z)
    (h : ∀ k, ρ k ∈ W.U) (s : Set (Stage κ))
    (e : ∀ i, p.eval W (Fin.cons (idx i) ρ) ↔ i ∈ s) :
    ZFSet.range (fun i : s => idx i.val) ∈ W.U := by
  refine World.cut a p ρ h ?_
  intro z
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨entry _,(e _).mpr i.property⟩
  rintro ⟨m,t⟩
  obtain ⟨i,rfl⟩ := entries.mp m
  exact ⟨⟨i,(e i).mp t⟩,rfl⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
