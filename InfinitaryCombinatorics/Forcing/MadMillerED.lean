import InfinitaryCombinatorics.Forcing.EDTreeFusion
import InfinitaryCombinatorics.Forcing.MadMillerRead
import InfinitaryCombinatorics.Forcing.SacksReading

/-!
# Miller preservation of strongly MAD families of functions

A direct single-step proof at the level of Definition 26 of Raghavan,
*Maximal almost disjoint families of functions*, for the forcing in
the Miller case of Theorem 52. The first fusion reads every Boolean
value. The second realizes every open dense test on the reading.
No countable model or iteration theorem is asserted.
-/

namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set MADTheory EDNames

/-- Code all finite truth tables by an infinite subset of the naturals.
Every sufficiently large possible code decides any fixed bit. -/
private theorem codes (b : ℕ → Algebra) (p : Poset) :
    ∃ v : ℕ → Algebra, cone p ≤ infiniteValue v ∧
      ∀ n, ∃ N, ∀ k ≥ N, v k ≤ b n ∨ v k ≤ (b n)ᶜ := by
  classical
  let a (i : ℕ) (x : Bool) := if x then b i else (b i)ᶜ
  have ha : PartitionName a := by
    constructor
    · intro i
      simp [iSup_bool_eq,a]
    intro i x y ne
    cases x <;> cases y <;> simp_all only [ne_eq,not_true_eq_false]
    all_goals simp [a]
  let Z := Σ n : ℕ, Fin n → Bool
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat Z
  let word (z : Z) := ⨅ j : Fin z.1, a j.val (z.2 j)
  let v (k : ℕ) := ⨆ z : Z, ⨆ _ : e z = k, word z
  refine ⟨v,le_iInf fun n => cone_le_iSup_iff.mpr ?_,?_⟩
  · intro q _
    have fin : (e ⁻¹' Iio n).Finite := (finite_lt_nat n).preimage inj.injOn
    obtain ⟨d,hd⟩ := (fin.image (fun z : Z => z.1)).bddAbove
    obtain ⟨r,rq,h⟩ := ha.decide_initial (d+1) q
    choose x hx using fun i : Fin (d+1) => h i.val i.isLt
    let z : Z := ⟨d+1,x⟩
    have ne : n ≤ e z := by
      by_contra! lt
      exact Nat.not_succ_le_self d (hd (mem_image_of_mem _ (show z ∈ e ⁻¹' Iio n from lt)))
    exact ⟨r,rq,e z,le_iSup_of_le ne (le_iSup_of_le z
      (le_iSup_of_le rfl (show cone r ≤ word z from le_iInf hx)))⟩
  intro n
  have fin : (⋃ d ∈ Iic n, range fun x : Fin d → Bool => e ⟨d,x⟩).Finite :=
    (finite_le_nat n).biUnion fun d _ => finite_range _
  obtain ⟨N,hN⟩ := fin.bddAbove
  refine ⟨N+1,fun k hk => ?_⟩
  by_cases h : ∃ z, e z = k
  · obtain ⟨z,he⟩ := h
    have nz : n < z.1 := by
      by_contra! l
      exact Nat.not_succ_le_self N (hk.trans (hN
        (mem_iUnion₂.mpr ⟨z.1,l,z.2,he⟩)))
    have hl : v k ≤ word z := by
      refine iSup_le fun y => iSup_le fun hy => ?_
      rw [inj (hy.trans he.symm)]
    have atn : v k ≤ a n (z.2 ⟨n,nz⟩) := hl.trans (iInf_le (fun j : Fin z.1 => a j.val (z.2 j)) ⟨n,nz⟩)
    cases hb : z.2 ⟨n,nz⟩
    · right; simpa [a,hb] using atn
    left; simpa [a,hb] using atn
  exact Or.inl (iSup_le fun z => iSup_le fun e => (h ⟨z,e⟩).elim)

private theorem deep {f : List ℕ → List ℕ} (hf : Separated f) (s : List ℕ)
    {q : Poset} (hq : q ≤ fuse f hf s) (n : ℕ) :
    ∃ r ≤ q, ∃ t, s <:+ t ∧ t.length = s.length + n ∧ r ≤ fuse f hf t := by
  induction n with
  | zero => exact ⟨q,le_rfl,s,List.suffix_refl _,rfl,hq⟩
  | succ n ih =>
    obtain ⟨u,uq,t,st,eq,ut⟩ := ih
    obtain ⟨r,ru,i,ri⟩ := child_dense ut
    exact ⟨r,ru.trans uq,i :: t,st.trans (List.suffix_cons _ _),congrArg Nat.succ eq,ri⟩

private theorem realize_ed {f : List ℕ → List ℕ} (hf : Separated f)
    (d : ℕ → Algebra) (hit : ∀ n s, ∃ t, s <:+ t ∧ cone (fuse f hf t) ≤ d n) :
    ∃ u ≤ fuse f hf [], ∀ n, cone u ≤ d n := by
  choose g ext win using hit
  let a := List.rec (motive := fun _ : List ℕ => List ℕ) (g 0 [])
    (fun i s t => g (s.length+1) (i :: t))
  have ha : Separated a := fun s =>
    ⟨id,Function.injective_id,fun i => ext (s.length+1) (i :: a s)⟩
  have good (s : List ℕ) : cone (fuse f hf (a s)) ≤ d s.length := by
    cases s with
    | nil => exact win 0 []
    | cons i t => exact win (t.length+1) (i :: a t)
  have hg := hf.comp ha
  have sub (s : List ℕ) : fuse (f ∘ a) hg s ≤ fuse f hf (a s) :=
    fuse_le fun t st => ⟨a t,ha.mono st,List.suffix_refl _⟩
  refine ⟨fuse (f ∘ a) hg [],fuse_le fun t _ =>
    ⟨a t,List.nil_suffix,List.suffix_refl _⟩,fun n => ?_⟩
  have h : cone (fuse (f ∘ a) hg []) ≤ ⨆ _ : Unit, d n := by
    refine cone_le_iSup_iff.mpr fun q hq => ?_
    obtain ⟨r,rq,s,_,eq,rs⟩ := deep hg [] hq n
    have hs : s.length = n := by simpa using eq
    exact ⟨r,rq,(),(cone_mono (rs.trans (sub _))).trans (hs ▸ good s)⟩
  simpa only [iSup_const] using h

theorem ed_reading (w : ℕ → ℕ → ℕ → Algebra) (p : Algebra) (nz : p ≠ ⊥) :
    ∃ J : Type, Countable J ∧ Nonempty J ∧ Nonempty (EDNames.Reading p w J) := by
  obtain ⟨_,⟨P,rfl⟩,lp⟩ := cone_dense.2 _ nz
  let b (m : ℕ) := w m.unpair.1 m.unpair.2.unpair.1 m.unpair.2.unpair.2
  obtain ⟨v,hv,dec⟩ := codes b P
  obtain ⟨R⟩ := reading hv
  have sub (s : List ℕ) : fuse R.node R.sep s ≤ R.tree s :=
    fuse_le fun t st => mem_of_le (R.anti st) (R.mem t)
  have low (s : List ℕ) : cone (fuse R.node R.sep s) ≤ p :=
    (cone_mono ((sub s).trans (R.below s))).trans lp
  refine ⟨List ℕ,inferInstance,inferInstance,⟨⟨fun s => cone (fuse R.node R.sep s),
    fun s => cone_pos _,low,fun t s => s <:+ t,?_,?_⟩⟩⟩
  · intro s i n m
    let j := Nat.pair i (Nat.pair n m)
    have bj : b j = w i n m := by simp [b,j]
    rw [← bj]
    intro pos
    obtain ⟨_,⟨q,rfl⟩,l⟩ := cone_dense.2 _ pos
    have comp : Compatible q (fuse R.node R.sep s) := cone_compat.mp (by
      exact fun e => cone_pos q (bot_unique ((le_inf le_rfl (l.trans inf_le_left)).trans_eq e)))
    obtain ⟨r,rq,rs⟩ := comp
    obtain ⟨N,hN⟩ := dec j
    obtain ⟨u,ur,t,st,eq,ut⟩ := deep R.sep s rs N
    have nt : N ≤ t.length := by omega
    have lv := (cone_mono (sub t)).trans (R.force t)
    refine ⟨t,st,?_⟩
    rcases hN _ (nt.trans (R.grow t)) with lt|lt
    · exact lv.trans lt
    have a := (cone_mono (ur.trans rq)).trans (l.trans inf_le_right)
    have c := (cone_mono ut).trans (lv.trans lt)
    exact (cone_pos u (bot_unique ((le_inf a c).trans inf_compl_eq_bot.le))).elim
  intro d hit
  obtain ⟨u,l,good⟩ := realize_ed R.sep d hit
  exact ⟨cone u,(cone_mono l).trans (low _),cone_pos u,good⟩

theorem preserves_strong_ed {F : Set (ℕ → ℕ)} (h : StronglyMADED F) :
    Preserved Algebra F :=
  preserved_of_readings h ed_reading

theorem preserves_tight_ed {F : Set (ℕ → ℕ)} (h : TightED F) :
    TreePreserved Algebra F :=
  treePreserved_of_readings h ed_reading

theorem preserves_maximal_ed {F : Set (ℕ → ℕ)} (h : StronglyMADED F)
    {v : ℕ → ℕ → Algebra} (hv : PartitionName v) :
    (⨅ f : F, tailValue different (checkName Algebra f.val) v) = ⊥ :=
  (preserves_strong_ed h).maximal hv

end InfinitaryCombinatorics.Forcing.MadMiller
