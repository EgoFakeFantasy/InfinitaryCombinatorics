import InfinitaryCombinatorics.MAD.PlusMiller
import InfinitaryCombinatorics.MAD.WeakBookkeeping

/-!
# The splitting coordinates on a Miller skeleton

For Guzmán's *There is a ⁺-Ramsey MAD family*, §§3–4, we retain
the actual first direction between consecutive split nodes. A further
skeleton is given by composition, not by arbitrary inclusion of labels.
All paths and directions below refer to ordinary trees in the ground
model, not to new forcing names.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey

open Set Cardinal Invariants Forcing.MadMiller

/-- A chart on a superperfect tree. Intermediate levels may be skipped. -/
structure Chart where
  node : List ℕ → List ℕ
  dir : List ℕ → ℕ → ℕ
  inj : ∀ s, Function.Injective (dir s)
  step : ∀ s i, dir s i :: node s <:+ node (i :: s)

namespace Chart

variable {p q r : Chart} {T : Set (List ℕ)} {a b : Set ℕ}

theorem sep (p : Chart) : Separated p.node := fun s => ⟨_,p.inj s,p.step s⟩

def comp (p q : Chart) : Chart where
  node := p.node ∘ q.node
  dir s := p.dir (q.node s) ∘ q.dir s
  inj _ := (p.inj _).comp (q.inj _)
  step s i := (p.step _ _).trans (p.sep.mono (q.step s i))

def full : Chart := ⟨id,fun _ => id,fun _ => Function.injective_id,
  fun _ _ => List.suffix_refl _⟩

def above (t : List ℕ) : Chart := ⟨fun s => s ++ t,fun _ => id,
  fun _ => Function.injective_id,fun _ _ => List.suffix_refl _⟩

def Refines (q p : Chart) : Prop := ∃ f, q = p.comp f

theorem refl (p : Chart) : Refines p p := ⟨full,rfl⟩

theorem Refines.trans (hr : Refines r q) (hq : Refines q p) : Refines r p := by
  obtain ⟨f,rfl⟩ := hr
  obtain ⟨g,rfl⟩ := hq
  exact ⟨g.comp f,rfl⟩

theorem Refines.root (hq : Refines q p) : p.node [] <:+ q.node [] := by
  obtain ⟨f,rfl⟩ := hq
  exact p.sep.mono (show [] <:+ f.node [] from List.nil_suffix)

def Through (p : Chart) (y : ℕ → ℕ) : Prop :=
  ∃ x, ∀ n, path y (p.node (path x n)).length = p.node (path x n)

def labels (p : Chart) (x : ℕ → ℕ) (n : ℕ) : ℕ := p.dir (path x n) (x n)

theorem label_mem {x y : ℕ → ℕ}
    (h : ∀ n, path y (p.node (path x n)).length = p.node (path x n)) (n : ℕ) :
    p.labels x n ∈ range y := by
  apply on_path (n := (p.node (path x (n+1))).length)
  rw [h]
  exact (p.step _ _).subset (List.mem_cons_self ..)

theorem path_through (p : Chart) (x : ℕ → ℕ) :
    ∃ y, ∀ n, path y (p.node (path x n)).length = p.node (path x n) := by
  obtain ⟨y,_,e⟩ := read (v := fun n => p.node (path x n))
    (fun n => p.sep.mono (path_mono x (Nat.le_succ n)))
    (fun n => (path_length _ _).ge.trans (grows p.sep _))
  exact ⟨y,fun n => (e n).symm⟩

private theorem path_before {y : ℕ → ℕ} {s t : List ℕ}
    (l : s <:+ t) (e : path y t.length = t) : path y s.length = s := by
  have h := path_mono y l.length_le
  rw [e] at h
  rcases List.suffix_or_suffix_of_suffix h l with r|r
  · exact r.eq_of_length (path_length _ _)
  exact (r.eq_of_length (path_length _ _).symm).symm

theorem direction {x y : ℕ → ℕ} {n : ℕ}
    (h : ∀ m, path y (p.node (path x m)).length = p.node (path x m)) :
    y (p.node (path x n)).length = p.labels x n := by
  have e := path_before (p.step (path x n) (x n)) (h (n+1))
  rw [List.length_cons, path] at e
  exact (List.cons.inj e).1

theorem Refines.through {y} (h : Refines q p) (hy : q.Through y) : p.Through y := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨x,hx⟩ := hy
  obtain ⟨z,hz⟩ := f.path_through x
  refine ⟨z,fun n => path_before (p.sep.mono ?_) (hx n)⟩
  have l := path_mono z ((path_length x n).ge.trans (grows f.sep _))
  rwa [hz] at l

def OnTree (p : Chart) (T : Set (List ℕ)) : Prop := ∀ s, p.node s ∈ T

def Rising (p : Chart) : Prop := ∀ s i, s.length ≤ p.dir s i

def Thin (p : Chart) (a : Set ℕ) : Prop := ∀ s, {i | p.dir s i ∈ a}.Finite

theorem Refines.onTree (h : Refines q p) (hp : OnTree p T) : OnTree q T := by
  obtain ⟨f,rfl⟩ := h
  exact fun _ => hp _

theorem Refines.rising (h : Refines q p) (hp : Rising p) : Rising q := by
  obtain ⟨f,rfl⟩ := h
  exact fun s i => (grows f.sep s).trans (hp (f.node s) (f.dir s i))

theorem Refines.thin (h : Refines q p) (hp : Thin p a) : Thin q a := by
  obtain ⟨f,rfl⟩ := h
  exact fun s => (hp (f.node s)).preimage (f := f.dir s) (f.inj s).injOn

/-- Keep infinitely many of the directions at each split, discarding
intermediate nodes only when already stretched in the original chart. -/
theorem select (D : List ℕ → Set ℕ) (h : ∀ s, (D s).Infinite) :
    ∃ f : Chart, (∀ s i, f.dir s i ∈ D (f.node s)) ∧
      (∀ s i, f.node (i :: s) = f.dir s i :: f.node s) ∧ f.node [] = [] := by
  let d (s) := (h s).natEmbedding _
  let u : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ) []
    (fun i _ s => (d s i).val :: s)
  exact ⟨⟨u,fun s i => (d (u s) i).val,fun _ => Subtype.val_injective.comp (d _).injective,
    fun _ _ => List.suffix_refl _⟩,fun s i => (d (u s) i).property,fun _ _ => rfl,rfl⟩

def Uniform (p : Chart) (a : Set ℕ) : Prop := ∀ s i, p.dir s i ∈ a

def Can (p : Chart) (a : Set ℕ) : Prop := ∃ q : Chart, Refines q p ∧ Uniform q a

theorem Refines.uniform (h : Refines q p) (hp : Uniform p a) : Uniform q a := by
  obtain ⟨f,rfl⟩ := h
  exact fun _ _ => hp _ _

theorem Refines.can (h : Refines q p) (hq : Can q a) : Can p a := by
  obtain ⟨r,hr,u⟩ := hq
  exact ⟨r,hr.trans h,u⟩

theorem Uniform.infinite (h : Uniform p a) : a.Infinite :=
  (infinite_range_of_injective (p.inj [])).mono (by rintro _ ⟨i,rfl⟩; exact h _ _)

theorem accepts (h : ∀ s, {i | p.dir s i ∈ a}.Infinite) : Can p a := by
  obtain ⟨f,hf,_⟩ := select _ h
  exact ⟨p.comp f,⟨f,rfl⟩,hf⟩

/-- A linked sequence of longer stems gives one real passing through
every chart, not merely through the first tree. -/
theorem fusion (P : ℕ → Chart)
    (le : ∀ n, Refines (P (n+1)) (P n))
    (grow : ∀ n, ((P n).node []).length < ((P (n+1)).node []).length) :
    ∃ y, ∀ n, Through (P n) y := by
  classical
  let v (n) := (P n).node []
  have mono : StrictMono fun n => (v n).length := strictMono_nat_of_lt_succ grow
  obtain ⟨y,_,ey⟩ := read (v := v) (fun n => (le n).root) mono.id_le
  choose f hf using le
  refine ⟨y,fun n => ?_⟩
  let G : ℕ → Chart := Nat.rec (motive := fun _ => Chart) full
    (fun i h => h.comp (f (n+i)))
  have eq (i : ℕ) : P (n+i) = (P n).comp (G i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_succ,hf (n+i),ih]
      rfl
  let u (i : ℕ) := (G i).node []
  have step (i) : u i <:+ u (i+1) :=
    (G i).sep.mono (show [] <:+ (f (n+i)).node [] from List.nil_suffix)
  have evalU (i) : (P n).node (u i) = v (n+i) :=
    congrArg (fun p : Chart => p.node []) (eq i).symm
  have inc : StrictMono fun i => (u i).length := by
    refine strictMono_nat_of_lt_succ fun i => lt_of_le_of_ne (step i).length_le ?_
    intro same
    have e := (step i).eq_of_length same
    have bad := congrArg (P n).node e
    rw [evalU i,evalU (i+1),Nat.add_succ] at bad
    exact (mono (Nat.lt_succ_self _)).ne (congrArg List.length bad)
  obtain ⟨x,hx,_⟩ := read step inc.id_le
  refine ⟨x,fun i => path_before ((P n).sep.mono (hx i)) ?_⟩
  rw [evalU]
  exact (ey _).symm

theorem Through.branch {y} (h : Through p y) (tree : OnTree p T)
    (down : ∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T) : ∀ n, path y n ∈ T := by
  obtain ⟨x,hx⟩ := h
  intro n
  have l := path_mono y ((path_length x n).ge.trans (grows p.sep _))
  rw [hx] at l
  exact down (tree _) l

theorem on_rows {A : Set (Set ℕ)} (hT : PositiveBranching A T)
    (escape : ∀ s, ¬ InIdeal A s → ∃ Y ⊆ s, Y.Infinite ∧ Y ∈ Orthogonal A) :
    ∃ p : Chart, OnTree p T ∧ Rising p ∧ ∀ a ∈ A, Thin p a := by
  classical
  have step (s : T) : ∃ Y ⊆ {i | i :: s.val ∈ T},
      Y.Infinite ∧ Y ∈ Orthogonal A ∧ ∀ i ∈ Y, s.val.length ≤ i := by
    obtain ⟨Y,sub,inf,o⟩ := escape _ (hT.2.2 _ s.property)
    exact ⟨Y \ Iio s.val.length,(diff_subset).trans sub,
      inf.diff (finite_lt_nat _),fun a ha => (o _ ha).subset
        (fun i hi => ⟨hi.1.1,hi.2⟩),fun _ hi => le_of_not_gt hi.2⟩
  choose Y sub inf ort large using step
  let d (s : T) := (inf s).natEmbedding _
  let u : List ℕ → T := List.rec (motive := fun _ => T) ⟨[],hT.1⟩
    (fun i _ s => ⟨(d s i).val :: s.val,sub s (d s i).property⟩)
  let p : Chart := ⟨fun s => (u s).val,fun s i => (d (u s) i).val,
    fun s => Subtype.val_injective.comp (d (u s)).injective,fun _ _ => List.suffix_refl _⟩
  refine ⟨p,fun s => (u s).property,fun s i =>
    (grows p.sep s).trans (large (u s) _ (d (u s) i).property),?_⟩
  intro a ha s
  exact ((ort (u s) a ha).preimage (p.inj s).injOn).subset
    (fun i h => ⟨(d (u s) i).property,h⟩)

end Chart
end InfinitaryCombinatorics.MADTheory.PlusRamsey
