import InfinitaryCombinatorics.PCF.Sh805.NormalBounds

/-!
# Comparing a true scale with its specified sum of inner laws

The rowwise assignment and the outer support are part of the data.
No disintegration is assumed for arbitrary ultrafilters.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section ScaleCut

variable {I : Type u} {J K : Ideal I} {A k : I → Cardinal.{u}}
  {χ τ ν : Cardinal.{u}} {s : Point τ → Section A} {z : Point τ} {g : I → Ordinal.{u}}

/-- Strictness here refers to the inequalities modulo J; the factors
themselves are unchanged. -/
structure RowScale (J : Ideal I) (s : Point τ → Section A) : Prop where
  inc : ∀ ⦃x y⦄, x < y → J.Eventually fun i => s x i < s y i
  cofinal : ∀ b : Section A, ∃ x, J.Eventually fun i => b i < s x i

theorem row_scale_exists (hr : ∀ j, (A j).IsRegular) (hj : J.IsProper)
    (ht : HasTrueCofinality (frame A J) (length τ)) :
    ∃ s : Point τ → Section A, RowScale J s := by
  obtain ⟨s,hc,hd⟩ := (tcf_iff_strict_sequence hr hj (true_length_regular hr hj ht)).mp ht
  exact ⟨s,hc,hd⟩

end ScaleCut

section SplitOrder

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

/-- Order on sections modulo the two ideals is both preserved and
reflected. We require actual strict cofinality of the image. -/
structure SplitOrder (J : Ideal I) (K : Ideal X) (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (Φ : Section a → Section b) : Prop where
  strict : ∀ y z, (J.Eventually fun i => y i < z i) ↔ K.Eventually fun j => Φ y j < Φ z j
  cofinal : ∀ z : Section b, ∃ y, K.Eventually fun j => z j < Φ y j

/-- Leave space for a return to the given scale after every
cofinal approximation in the image. -/
theorem split_order_skip (ht : τ.IsRegular) (d : Point τ → Point τ) :
    ∃ f : Point τ → Point τ, (∀ i, i < f i) ∧ ∀ i j, i < j → d (f i) < f j := by
  let _ := Cardinal.noMaxOrder ht.aleph0_le
  have step (i : Point τ) (v : ∀ j, j < i → Point τ) :
      ∃ t, i < t ∧ ∀ j (h : j < i), d (v j h) < t := by
    obtain ⟨y,hy⟩ := strict_bound ht (initial_small i) (fun j => d (v j.val j.property))
    obtain ⟨z,hz⟩ := exists_gt (max i y)
    exact ⟨z,(max_lt_iff.mp hz).1,fun j h => (hy ⟨j,h⟩).trans (max_lt_iff.mp hz).2⟩
  let f : Point τ → Point τ := WellFounded.fix wellFounded_lt (fun i v => (step i v).choose)
  have spec (i) : i < f i ∧ ∀ j < i, d (f j) < f i := by
    have he : f i = (step i (fun j _ => f j)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step i _).choose_spec
  exact ⟨f,fun i => (spec i).1,fun i j h => (spec j).2 i h⟩

end SplitOrder

section SplitReflection

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

theorem SplitOrder.tcf (w : SplitOrder J K a b Φ)
    (hj : J.IsProper) (hk : K.IsProper)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ j, (b j).IsRegular) :
    HasTrueCofinality (frame a J) (length τ) ↔
      HasTrueCofinality (frame b K) (length τ) := by
  constructor
  · intro h
    have ht := true_length_regular ha hj h
    obtain ⟨s,hs,hc⟩ := (tcf_iff_strict_sequence ha hj ht).mp h
    refine (tcf_iff_strict_sequence hb hk ht).mpr
      ⟨fun x => Φ (s x),fun _ _ he => (w.strict _ _).mp (hs he),?_⟩
    intro z
    obtain ⟨y,hy⟩ := w.cofinal z
    obtain ⟨x,hx⟩ := hc y
    exact ⟨x,K.eventually_mono (K.eventually_and hy ((w.strict _ _).mp hx))
      fun _ h => h.1.trans h.2⟩
  intro h
  have ht := true_length_regular hb hk h
  obtain ⟨s,hs,hc⟩ := (tcf_iff_strict_sequence hb hk ht).mp h
  choose y hy using fun x => w.cofinal (s x)
  choose d hd using fun x => hc (Φ (y x))
  obtain ⟨f,hf,hskip⟩ := split_order_skip ht d
  refine (tcf_iff_strict_sequence ha hj ht).mpr ⟨fun x => y (f x),?_,?_⟩
  · intro x z hx
    exact (w.strict _ _).mpr (K.eventually_mono (K.eventually_and (hd (f x))
      (K.eventually_and (hs (hskip x z hx)) (hy (f z)))) fun _ h =>
        h.1.trans (h.2.1.trans h.2.2))
  intro g
  obtain ⟨x,hx⟩ := hc (Φ g)
  exact ⟨x,(w.strict _ _).mpr (K.eventually_mono (K.eventually_and hx
    (K.eventually_and (hs (hf x)) (hy (f x)))) fun _ h => h.1.trans (h.2.1.trans h.2.2))⟩

end SplitReflection

section SplitLaw

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

structure SplitLaw (J : Ideal I) (D : I → Ideal X) (E : Set I) (π : X → I) : Prop where
  proper : J.IsProper
  large : J.Eventually (· ∈ E)
  inner : ∀ i ∈ E, (D i).IsProper
  cells : ∀ i ∈ E, (D i).Eventually fun x => π x = i

theorem SplitLaw.proper_flat (w : SplitLaw J D E π) : (J.fubini D).IsProper :=
  fun h => w.proper.not_eventually_false (J.eventually_mono
    (J.eventually_and w.large (show J.Eventually fun i => (D i).Small (fun _ => True) from h))
    fun i h => w.inner i h.1 h.2)

end SplitLaw

section SplitScale

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

/-- No assumption that the outer law is an ultrafilter, and no
uniform lower bound on the size of the coordinates. -/
theorem SplitLaw.order (w : SplitLaw J D E π)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (ht : ∀ i ∈ E, HasTrueCofinality (frame b (D i)) (length (a i))) :
    ∃ Φ, SplitOrder J (J.fubini D) a b Φ := by
  classical
  let defaultRow : Section b := fun x => Classical.choice (point_nonempty (hb x))
  have hh (i) : ∃ s : Point (a i) → Section b, i ∈ E → RowScale (D i) s := by
    by_cases hi : i ∈ E
    · obtain ⟨s,hs⟩ := row_scale_exists hb (w.inner i hi) (ht _ hi)
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ => defaultRow,fun h => (hi h).elim⟩
  choose s hs using hh
  let Φ (y : Section a) : Section b := fun x => s (π x) (y (π x)) x
  have eq (i) (hi : i ∈ E) (y : Section a) :
      (D i).Eventually fun x => Φ y x = s i (y i) x := by
    apply (D i).eventually_mono (w.cells i hi)
    intro x hx
    exact congrArg (fun l => s l (y l) x) hx
  refine ⟨Φ,fun y z => ⟨fun h => ?_,fun h => ?_⟩,fun z => ?_⟩
  · apply J.eventually_mono (J.eventually_and w.large h)
    rintro i ⟨hi,hy⟩
    apply (D i).eventually_mono ((D i).eventually_and (eq i hi y)
      ((D i).eventually_and ((hs i hi).inc hy) (eq i hi z)))
    exact fun _ h => h.1.trans_lt (h.2.1.trans_eq h.2.2.symm)
  · apply J.eventually_mono (J.eventually_and w.large h)
    rintro i ⟨hi,hlt⟩
    have hl : (D i).Eventually fun x => s i (y i) x < s i (z i) x :=
      (D i).eventually_mono ((D i).eventually_and (eq i hi y)
        ((D i).eventually_and hlt (eq i hi z))) fun _ h =>
        h.1.symm.trans_lt (h.2.1.trans_eq h.2.2)
    rcases lt_trichotomy (y i) (z i) with h|h|h
    · exact h
    · exact ((w.inner _ hi).not_eventually_of_forall_not
        (fun x hh => hh.ne (congrArg (fun u => s i u x) h)) hl).elim
    exact ((w.inner _ hi).not_eventually_false ((D i).eventually_mono
      ((D i).eventually_and hl ((hs i hi).inc h)) fun _ h => h.1.not_ge h.2.le)).elim
  have hx (i) : ∃ u : Point (a i), i ∈ E → (D i).Eventually fun x => z x < s i u x := by
    by_cases hi : i ∈ E
    · obtain ⟨u,hu⟩ := (hs i hi).cofinal z
      exact ⟨u,fun _ => hu⟩
    exact ⟨Classical.choice (point_nonempty (ha i)),fun h => (hi h).elim⟩
  choose y hy using hx
  refine ⟨y,J.eventually_mono w.large fun i hi => ?_⟩
  exact (D i).eventually_mono ((D i).eventually_and (hy i hi) (eq i hi y))
    fun _ h => h.1.trans_eq h.2.symm

end SplitScale

section LowCutOwner

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

/-- On each inner ladder the owner of a point is eventually the
correct outer address; the outer addresses themselves drop out. -/
theorem low_cut_owner (he : StrictMono e)
    (hd : ∀ m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually fun l => l < e m)
    (hf : ∀ m, ∀ j < e m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually fun l => j < l) :
    ∃ q : Point δ → Point δ, (∀ l, q l ∈ range e) ∧
      ∀ m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually
        fun l => q l = e m ∧ l ∉ range e := by
  classical
  have h (l : Point δ) : ∃ t ∈ range e, ∀ m, l < e m → l < t ∧ t ≤ e m := by
    by_cases hx : (range e ∩ Ioi l).Nonempty
    · obtain ⟨t,ht,hl⟩ := wellFounded_lt.has_min _ hx
      exact ⟨t,ht.1,fun m hm => ⟨ht.2,le_of_not_gt (hl _ ⟨mem_range_self m,hm⟩)⟩⟩
    exact ⟨e 0,mem_range_self _,fun m hm => (hx ⟨e m,mem_range_self m,hm⟩).elim⟩
  choose q hq hp using h
  refine ⟨q,hq,fun m => ?_⟩
  let J := (Ideal.finiteSet ℕ).pushforward (x (e m))
  have ha : J.Eventually fun l => ∀ n < m, e n < l := by
    cases m with
    | zero => exact J.eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
    | succ m =>
      exact J.eventually_mono (hf _ _ (he (Nat.lt_succ_self m))) fun _ h n hn =>
        (he.monotone (Nat.le_of_lt_succ hn)).trans_lt h
  apply J.eventually_mono (J.eventually_and (hd m) ha)
  rintro l ⟨hl,ha⟩
  obtain ⟨u,hu⟩ := hq l
  obtain ⟨hx,hy⟩ := hp l m hl
  have hm : m ≤ u := le_of_not_gt fun hu' => hx.not_ge (hu.ge.trans (ha u hu').le)
  refine ⟨le_antisymm hy ((he.monotone hm).trans_eq hu),?_⟩
  rintro ⟨n,rfl⟩
  exact (ha n (he.lt_iff_lt.mp hl)).false

end LowCutOwner

section LowCutAssembly

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

noncomputable def innerCutLaw (x : Point δ → ℕ → Point δ) (j : Point δ) : Ideal (Point δ) :=
  (Ideal.finiteSet ℕ).pushforward (x j)

end LowCutAssembly

section LawOnSubladder

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- Choose the values only after the ladder is given. No restriction
on the number of smaller possible values of a product. -/
theorem thin_return_ladder {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {X : Type} [Countable X] [Nonempty X] {z : ℕ → I}
    (hm : StrictMono z) {A : X → I → Cardinal.{u}}
    (hr : ∀ n j, (A n j).IsRegular) (hp : ∀ n j, #I < A n j) :
    ∃ (f : ℕ → I) (c : X → Cardinal.{u}), StrictMono f ∧ (∀ m, f m ∈ range z) ∧
      ((Ideal.finiteSet ℕ).pushforward z).Le ((Ideal.finiteSet ℕ).pushforward f) ∧
      ∀ n, HasTrueCofinality (frame (A n) ((Ideal.finiteSet ℕ).pushforward f))
        (length (c n)) := by
  classical
  let J := (Ideal.finiteSet ℕ).pushforward z
  let P (n : ℕ) (j : I) := z n < j
  have ht (n) : J.Eventually (P n) := by
    apply (Ideal.finiteSet_small_iff _).mpr
    exact (finite_lt_nat (n+1)).subset fun m h => Nat.lt_succ_of_le
      (le_of_not_gt fun h' => h (hm h'))
  have hs : J.Eventually (· ∈ range z) :=
    (Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending J
    (Ideal.finiteSet_isProper.pushforward _)
  have hw : LawPositive (fun V => ∀ n, V.Eventually (P n)) (range z) :=
    ⟨U,hU,fun n => he _ (ht n),he _ hs⟩
  have hn (V : Ideal I) (_ : V.IsUltrafilterDual) (hz : V.Eventually (· ∈ range z))
      (hh : ∀ n, V.Eventually (P n)) (j) : V ≠ Ideal.excludePoint j := by
    rintro rfl
    obtain ⟨n,rfl⟩ : j ∈ range z := not_not.mp hz
    exact hh n (lt_irrefl _)
  obtain ⟨v,hv⟩ := exists_surjective_nat X
  obtain ⟨f,b,hf,hz,_,hb,_⟩ := simultaneous_frechet_minima hw hn
    (fun n => hr (v n)) (fun n => hp (v n))
  choose p hq using hv
  refine ⟨f,b ∘ p,hf,hz,?_,fun n => ?_⟩
  · intro Y hY
    have ht' := ((Ideal.finiteSet_small_iff _).mp hY).image z
    apply (Ideal.finiteSet_small_iff _).mpr
    apply (ht'.preimage hf.injective.injOn).subset
    intro m hm'
    obtain ⟨l,hl⟩ := hz m
    exact ⟨l,show Y (z l) from hl.symm ▸ hm',hl⟩
  simpa only [hq,Function.comp_apply] using hb (p n)

end LawOnSubladder

section FullReturnProducts

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- Slot zero is the terminal row, positive slots are the actual
finite successor rows.  c records the flattened readings and d the
direct ones on the owners. No equality between them is assumed. -/
structure FullReturnProducts (k : Point δ → Cardinal.{u}) (e f : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (c d : ℕ → Cardinal.{u}) : Prop where
  increasing : StrictMono f
  sites : ∀ m, f m ∈ range e
  refinement : ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f)
  proper : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).IsProper
  flat : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)))
    (length (c n))
  direct : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward f)) (length (d n))

end FullReturnProducts

section LockedReturn

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem horizontalRow_extension (ha : ∀ j, ℵ₀ ≤ k j)
    (hJ : J.IsProper) (hK : K.IsProper) (he : J.Le K)
    (ht : HasTrueCofinality (frame (horizontalRow k n) J) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k n) K) (length τ) := by
  have hr (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  have hv := true_length_regular hr hJ ht
  obtain ⟨u,hu,hc⟩ := (tcf_iff_strict_sequence hr hJ hv).mp ht
  refine (tcf_iff_strict_sequence hr hK hv).mpr ⟨u,fun _ _ h => he _ (hu h),fun y => ?_⟩
  obtain ⟨i,hi⟩ := hc y
  exact ⟨i,he _ hi⟩

end LockedReturn

end InfinitaryCombinatorics.PCF
