import InfinitaryCombinatorics.Forcing.MadMiller
import InfinitaryCombinatorics.Forcing.SmallSplitting

/-! Master conditions for the full superperfect tree order. Keep one
splitting node per address, meeting a dense requirement before choosing
the next node. The fronts need only be predense below the fusion. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set Cardinal

theorem size : #Poset ≤ 𝔠 := by
  refine (mk_le_of_injective (f := Poset.tree) ?_).trans ?_
  · rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e
    cases e
    rfl
  rw [mk_set,← two_power_aleph0]
  exact power_le_power_left (by norm_num) (mk_le_aleph0_iff.mpr inferInstance)

theorem front_dense {f : List ℕ → List ℕ} {h : Separated f} {p : Poset}
    (hp : p ≤ fuse f h []) (n : ℕ) :
    ∃ q ≤ p, ∃ s : List ℕ, s.length = n ∧ q ≤ fuse f h s := by
  induction n with
  | zero => exact ⟨p,le_rfl,[],rfl,hp⟩
  | succ n ih =>
    obtain ⟨r,l,s,eq,u⟩ := ih
    obtain ⟨q,w,i,v⟩ := child_dense u
    exact ⟨q,w.trans l,i :: s,congrArg Nat.succ eq,v⟩

/-- A countable trace need only be closed under restrictions to nodes. -/
theorem properOnClub : ProperOnClub Poset := by
  classical
  let K (p : Poset) := range fun s : p.tree => cut p s.val s.property
  refine ProperOnClub.of_meeting (K := K) (fun p => countable_range _) ?_
  intro M _ cl p hp g l stay
  let A := {z : Poset × List ℕ // z.1 ∈ M ∧ z.2 ∈ z.1.tree}
  let input (a : A) := cut a.val.1 a.val.2 a.property.2
  let T (n : ℕ) (a : A) := g n (input a)
  have start (a : A) : input a ∈ M := cl _ a.property.1 ⟨⟨_,a.property.2⟩,rfl⟩
  have node (n : ℕ) (a : A) : ∃ t ∈ (T n a).tree, a.val.2 <:+ t ∧
      ∃ d : ℕ ↪ ℕ, ∀ i, d i :: t ∈ (T n a).tree := by
    have mem : a.val.2 ∈ (T n a).tree :=
      through_of_comparable fun _ m => (mem_of_le (l n (input a)) m).2
    obtain ⟨t,h,e,inf⟩ := (T n a).split _ mem
    let d := inf.natEmbedding _
    exact ⟨t,h,e,⟨fun i => (d i).val,Subtype.val_injective.comp d.injective⟩,
      fun i => (d i).property⟩
  choose t ht ext dirs using node
  choose d hd using dirs
  let R : List ℕ → A := List.rec (motive := fun _ => A) ⟨(p,[]),hp,p.root⟩
    (fun i s a => ⟨(T s.length a,d s.length a i :: t s.length a),
      stay _ _ (start a),hd _ _ i⟩)
  let f (s : List ℕ) := t s.length (R s)
  let U (s : List ℕ) := T s.length (R s)
  have sep : Separated f := fun s =>
    ⟨d s.length (R s),(d s.length (R s)).injective,fun i => ext _ (R (i :: s))⟩
  have down (s : List ℕ) : U s ≤ (R s).val.1 :=
    (l _ (input (R s))).trans (cut_le (R s).property.2)
  have sub (s : List ℕ) : fuse f sep s ≤ U s := by
    refine fuse_le fun w sw => ?_
    have anti : U w ≤ U s := by
      obtain ⟨a,rfl⟩ := sw
      induction a with
      | nil => exact le_rfl
      | cons i a ih => exact (down (i :: (a ++ s))).trans ih
    exact mem_of_le anti (ht _ _)
  refine ⟨fuse f sep [],(sub []).trans (down []),fun n r hr => ?_⟩
  obtain ⟨q,w,s,rfl,v⟩ := front_dense hr n
  exact ⟨input (R s),start _,q,w,v.trans (sub s)⟩

theorem invariants_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues Algebra ℵ₁ ∧ SplittingValues Algebra ℵ₁ :=
  ⟨properOnClub.baire_slalom_ch size ch,properOnClub.splitting_ch size ch⟩

end InfinitaryCombinatorics.Forcing.MadMiller
