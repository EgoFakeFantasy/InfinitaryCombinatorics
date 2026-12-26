import InfinitaryCombinatorics.StrongGuessing.Exclusions

/-! # From intersections with clubs to inclusion in clubs

For each piece of the square we seek one club to intersect with
every row. If every choice had a counterexample, successive
intersections would remove a new point from one fixed small
row at each of κ stages.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {δ : Ordinal.{u}} {S D : Set X}

def Reservoir (κ : Cardinal.{u}) (C : X → Set X) (S : Set X) (δ : Ordinal.{u}) : Prop :=
  ∀ E, IsClub E → ∃ z ∈ S, Limit z ∧ #(C z) < κ ∧
    z ∈ StrictLimitPoints (C z ∩ E) ∧ Rich κ δ z (C z ∩ E)

def CapturesBy (κ : Cardinal.{u}) (C : X → Set X) (S : Set X) (δ : Ordinal.{u})
    (D : Set X) : Prop :=
  ∀ E, IsClub E → ∃ z ∈ S, Limit z ∧ C z ∩ D ⊆ E ∧
    z ∈ StrictLimitPoints (C z ∩ D) ∧ Rich κ δ z (C z ∩ D)

theorem Rich.mono (h : Rich κ δ z s) (inc : s ⊆ t) (small : #t < κ) : Rich κ δ z t := by
  refine ⟨small,?_⟩
  exact h.2.imp (fun a => ⟨a.1,a.2.trans (type_mono inc)⟩) id

theorem Reservoir.capture (hk : ℵ₀ ≤ κ) {C : Height κ → Set (Height κ)}
    {S : Set (Height κ)} (h : Reservoir κ C S δ) :
    ∃ D, IsClub D ∧ CapturesBy κ C S δ D := by
  by_contra no
  have avoid (D : Set (Height κ)) : ∃ F, IsClub F ∧ (IsClub D →
      ¬ ∃ z ∈ S, Limit z ∧ C z ∩ D ⊆ F ∧
        z ∈ StrictLimitPoints (C z ∩ D) ∧ Rich κ δ z (C z ∩ D)) := by
    by_cases d : IsClub D
    · have fail : ¬ CapturesBy κ C S δ D := fun p => no ⟨D,d,p⟩
      obtain ⟨F,w⟩ := not_forall.mp fail
      obtain ⟨f,t⟩ := not_imp.mp w
      exact ⟨F,f,fun _ => t⟩
    exact ⟨univ,IsClub.univ,fun a => (d a).elim⟩
  choose F cf miss using avoid
  let test (_ : Index κ) := F
  let E := ⋂ i : Index κ, F (remaining test i)
  have ce : IsClub E := height_inter hk (index_card κ).le (fun i => cf (remaining test i))
  obtain ⟨z,m,l,small,a,r⟩ := h E ce
  obtain ⟨i,stop⟩ := remaining_stable test (small.trans_eq (index_card κ).symm)
  have ci : IsClub (remaining test i) := by
    rw [remaining_eq]
    exact height_inter hk (PCF.initial_small i).le (fun _ => cf _)
  have inc : C z ∩ E ⊆ C z ∩ remaining test i :=
    fun _ k => ⟨k.1,remaining_mem.mpr (fun j _ => mem_iInter.mp k.2 j)⟩
  exact miss _ ci ⟨z,m,l,fun _ b => stop _ b.1 b.2,strictLimitPoints_mono inc a,
    r.mono inc ((mk_le_mk_of_subset inter_subset_left).trans_lt small)⟩

omit [WellFoundedLT X] in
theorem trim_inter (c : CoherentClubs C) (d : IsClub D) (l : Limit z)
    (eq : A z = C z ∩ D) (a : z ∈ StrictLimitPoints (C z ∩ D)) :
    trim C A z = C z ∩ D := by
  rw [trim,eq,ite_eq_left a]
  apply Subset.antisymm
  · rintro y ⟨m,h⟩
    exact m.elim id (fun k => ⟨(c.1 z l).2.2 _ h (strictLimitPoints_mono inter_subset_left k),
      strictLimitPoints_subset_of_dirSupClosed d.dirSupClosed
        (strictLimitPoints_mono inter_subset_right k)⟩)
  exact fun _ m => ⟨Or.inl m,(c.1 _ l).1 m.1⟩

theorem SplitSquare.of_reservoir (hk : ℵ₀ ≤ κ) {C : Height κ → Set (Height κ)}
    {I : Type u} {e : Height κ → I} (b : I → Ordinal.{u}) (c : SquareRows κ C)
    (stable : Stable C e)
    (h : ∀ θ < κ.ord, ∃ i, θ ≤ b i ∧ Reservoir κ C {z | e z = i} (b i)) :
    SplitSquare κ (Height κ) := by
  have ex (i : I) : ∃ D, IsClub D ∧ (Reservoir κ C {z | e z = i} (b i) →
      CapturesBy κ C {z | e z = i} (b i) D) := by
    by_cases r : Reservoir κ C {z | e z = i} (b i)
    · obtain ⟨D,d,a⟩ := r.capture hk
      exact ⟨D,d,fun _ => a⟩
    exact ⟨univ,IsClub.univ,fun u => (r u).elim⟩
  choose D cd solve using ex
  let A (z) := C z ∩ D (e z)
  have m : Marks C A := by
    refine ⟨fun _ _ => inter_subset_left,?_⟩
    intro z l y yz a
    rw [show A y = C y ∩ D (e y) from rfl,c.clubs.2 _ l _ yz a,stable _ l _ yz a,
      inter_right_comm]
  have st : Stable (trim C A) e :=
    fun _ l _ yz a => stable _ l _ yz (strictLimitPoints_mono (m.subset c.clubs l) a)
  refine ⟨_,I,e,b,m.square c,st,?_⟩
  intro θ lt
  obtain ⟨i,hi,r⟩ := h _ lt
  refine ⟨i,hi,?_⟩
  intro E ce
  obtain ⟨z,zs,l,k,a,t⟩ := solve _ r E ce
  have eq : A z = C z ∩ D i := congrArg (fun j => C z ∩ D j) zs
  refine ⟨z,zs,l,?_⟩
  rw [trim_inter c.clubs (cd i) l eq a]
  exact ⟨k,t⟩


end InfinitaryCombinatorics.StrongGuessing
