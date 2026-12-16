import InfinitaryCombinatorics.PCF.Sh805.DoubleRows

/-!
# Excluding late values in the first block

The omission holds for every tail law on the trimmed set, not just
for the particular law used to choose the signed answers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section SignedTailCells

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- The implication inside the last conjunct is deliberate: at a
particular owner, the eventual inner answer to a fixed test need not
yet coincide with the eventual outer answer. -/
def signedCell (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (q : Point δ → Point δ) (V : ℕ → Point δ → Prop) (s : ℕ) : Set (Point δ) :=
  {l | l ∈ range (x (e s)) ∧ l < e s ∧ q l = e s ∧ l ∉ range e ∧
    (∀ m < s, e m < l) ∧ ∀ m < s, (innerCutLaw x (e s)).Eventually (V m) → V m l}

theorem DoubleRowSource.signed_cell (w : DoubleRowSource k T X i P e x q L b c z)
    (V : ℕ → Point δ → Prop) (s : ℕ) :
    (innerCutLaw x (e s)).Eventually (· ∈ signedCell e x q V s) := by
  let D := innerCutLaw x (e s)
  have hp := w.inner _ (mem_range_self s)
  have hr : D.Eventually fun l => l ∈ range (x (e s)) ∧ l < e s :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨mem_range_self m,(hp.sites m).2⟩
  have he (t : ℕ) : D.Eventually fun l => ∀ m < t, D.Eventually (V m) → V m l := by
    induction t with
    | zero => exact D.eventually_of_forall fun _ _ h0 => False.elim (Nat.not_lt_zero _ h0)
    | succ t ih =>
      have h : D.Eventually fun l => D.Eventually (V t) → V t l := by
        by_cases htv : D.Eventually (V t)
        · exact D.eventually_mono htv fun _ h _ => h
        exact D.eventually_of_forall fun _ ht => False.elim (htv ht)
      refine D.eventually_mono (D.eventually_and ih h) fun _ hl m hm => ?_
      rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl|hlt
      · exact hl.2
      exact hl.1 _ hlt
  have hl : D.Eventually fun l => ∀ m < s, e m < l := by
    have aux (t : ℕ) (ht : t ≤ s) : D.Eventually fun l => ∀ m < t, e m < l := by
      cases t with
      | zero => exact D.eventually_of_forall fun _ _ h0 => False.elim (Nat.not_lt_zero _ h0)
      | succ t =>
        exact D.eventually_mono (hp.finalSeg _ (w.increasing ht))
          fun _ h m hm => (w.increasing.monotone (Nat.lt_succ_iff.mp hm)).trans_lt h
    exact aux s le_rfl
  exact D.eventually_mono (D.eventually_and (D.eventually_and hr (w.cells _ (mem_range_self s)))
    (D.eventually_and hl (he s))) fun _ hh =>
      ⟨hh.1.1.1,hh.1.1.2,hh.1.2.1,hh.1.2.2,hh.2⟩

end SignedTailCells

section SignedTailLeaves

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

structure SignedTailLeaves (T X : Set (Point δ)) (i : Point δ)
    (P : ℕ × ℕ → Point δ → Prop) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (z : ℕ × ℕ → Prop) (Y : Set (Point δ)) : Prop where
  pool : Y ⊆ X
  leaves : ∀ l ∈ Y, ∃ s, l ∈ range (x (e s)) ∧ l < e s ∧ q l = e s ∧
    l ∉ range e ∧ (∀ m < s, e m < l) ∧ e s ∈ T
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually (· ∈ Y)
  signs : ∀ t, ∃ j < i, ∀ l ∈ Y, j < l → (P t l ↔ z t)

theorem DoubleRowSource.trim (w : DoubleRowSource k T X i P e x q L b c z) :
    ∃ Y, SignedTailLeaves T X i P e x q z Y := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × ℕ)
  let V (m : ℕ) (l) := P (g m) l ↔ z (g m)
  let Y := ⋃ s, signedCell e x q V s
  have ht (l) (hl : l ∈ Y) := mem_iUnion.mp hl
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨s,hs⟩ := ht l hl
    obtain ⟨m,rfl⟩ := hs.1
    exact ((w.inner _ (mem_range_self s)).sites m).1
  · intro l hl
    obtain ⟨s,hs⟩ := ht l hl
    exact ⟨s,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,(w.outer s).1⟩
  · rintro _ ⟨s,rfl⟩
    exact (innerCutLaw x _).eventually_mono (w.signed_cell V s)
      fun l hl => mem_iUnion.mpr ⟨s,hl⟩
  intro t
  obtain ⟨m,rfl⟩ := hg t
  have hfin : {s | ¬ (innerCutLaw x (e s)).Eventually (V m)}.Finite :=
    (Ideal.finiteSet_small_iff _).mp (w.sign (g m))
  obtain ⟨d,hd⟩ := hfin.bddAbove
  refine ⟨e (max m d),(w.outer _).2,fun l hl hlt => ?_⟩
  obtain ⟨s,hs⟩ := ht l hl
  have hms := w.increasing.lt_iff_lt.mp (hlt.trans hs.2.1)
  have hw : (innerCutLaw x (e s)).Eventually (V m) :=
    Classical.byContradiction fun hno => ((le_max_right _ _).trans_lt hms).not_ge (hd hno)
  exact hs.2.2.2.2.2 _ ((le_max_left _ _).trans_lt hms) hw

end SignedTailLeaves

section SharedLeafOmissions

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

def firstHatTest (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (t : ℕ × ℕ) (l : Point δ) : Prop :=
  (l,t.1+1) ∈ G (finStep (k i) (t.2+1))

def OmitsFirstBlock (k : Point δ → Cardinal.{u}) (Y : Set (Point δ))
    (i : Point δ) (R : ℕ) : Prop :=
  ∀ U, CutLaw Y i U → ∀ m r, R ≤ r →
    ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1)))

theorem SignedTailLeaves.bound_row
    (p : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y)
    (h : CutRowData k μ G C) (m : ℕ) :
    ∃ R : ℕ, ∀ U, CutLaw Y i U → ∀ r ≥ R,
      ¬ HasTrueCofinality (frame (horizontalRow k (m+1)) U) (length (finStep (k i) (r+1))) := by
  have aux (U) (hu : CutLaw Y i U) (r) :
      U.Eventually fun l => ((l,m+1) ∈ G (finStep (k i) (r+1)) ↔ z (m,r)) := by
    obtain ⟨j,hj,he⟩ := p.signs (m,r)
    exact U.eventually_mono (U.eventually_and hu.sites (hu.finalSeg _ hj))
      fun l hl => he l hl.1.1 hl.2
  by_cases hz : ∃ r, z (m,r)
  · obtain ⟨t,ht⟩ := hz
    refine ⟨t+1,fun U hu r hr hv => ?_⟩
    have he : U.Eventually fun l => (l,m+1) ∈ G (finStep (k i) (t+1)) :=
      U.eventually_mono (aux U hu t) fun _ hx => hx.mpr ht
    have hle := pairedRow_le_of_generator (h := fun _ => m) h.aleph h.size h.system hu.ultra hv he
    exact (finStep_strictMono (k i) (Nat.succ_lt_succ (show t < r from hr))).not_ge hle
  refine ⟨0,fun U hu r _ hv => ?_⟩
  have he := pairedRow_generator (h := fun _ => m) h.aleph h.size h.system hu.ultra hv
  exact hu.ultra.1.not_eventually_of_forall_not
    (fun _ hx => hz ⟨r,hx.1.mp hx.2⟩) (U.eventually_and (aux U hu r) he)

theorem SignedTailLeaves.omit
    (p : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y)
    (h : CutRowData k μ G C)
    (hi : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ) :
    ∃ R, OmitsFirstBlock k Y i R := by
  choose d hd using p.bound_row h
  obtain ⟨R,hR⟩ := ((finite_lt_nat a).image d).bddAbove
  refine ⟨R,fun U hu m r hr hv => ?_⟩
  rcases lt_or_ge m a with hm|hm
  · exact hd m U hu r ((hR (mem_image_of_mem d hm)).trans hr) hv
  obtain ⟨_,_,_,hw⟩ := hi U (hu.enlarge p.pool)
  obtain ⟨ν,_,ht,hν⟩ := hw m hm
  exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
    (((lt_finStep_succ _ _).trans_le hν).le.trans_eq (unique_tcf _ ht hv))

end SharedLeafOmissions

section SharedLeafLaws

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

theorem all_tail_to_frechet (hi : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hu : ∀ U, U.IsUltrafilterDual → J.Le U → CutLaw X i U)
    (ht : ∀ n, HasTrueCofinality (frame (horizontalRow k n) J) (length (c n))) :
    FullRowsOn k J i a (c 0) := by
  obtain ⟨W,hW,hJ⟩ := exists_ultrafilterDual_ideal_extending J hp
  obtain ⟨τ,hτ,hh,hw⟩ := hi W (hu W hW hJ)
  have hx (n) := horizontalRow_extension ha hp hW.1 hJ (ht n)
  have he := unique_tcf _ hτ (hx 0)
  refine ⟨ht 0,hh.trans_eq he,fun n hn => ?_⟩
  obtain ⟨ν,hν,ht',hlo⟩ := hw n hn
  have he' := unique_tcf _ ht' (hx (n+1))
  exact ⟨c (n+1),he'.symm.trans_le (hν.trans_eq he),ht (n+1),hlo.trans_eq he'⟩

end SharedLeafLaws

section SharedCutWitness

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

structure SharedCutWitness (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E T X Y : Set (Point δ))
    (i : Point δ) (a R : ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop where
  source : DoubleRowSource k T X i (firstHatTest k G i) e x q L b c z
  pool : X ⊆ E
  countable : X.Countable
  top : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ
  trimmed : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y
  omitted : OmitsFirstBlock k Y i R
  singular : ∀ l ∈ Y, (k l).IsSingular

theorem SharedCutWitness.high (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    FullRowsOn k J i a (c 0) := by
  have p := w.source.products ha
  exact all_tail_to_frechet (c := c) w.top ha hp
    (fun _ hu he => w.source.leaf_tail hu (fun _ h => he _ (hl _ h)))
    (fun n => horizontalRow_extension ha p.proper hp hl (p.flat n))

end SharedCutWitness

section SharedCutStationarity

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

def SharedHighLeaves (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E H : Set (Point δ))
    (i : Point δ) (a R : ℕ) : Prop :=
  ∃ T X Y e x q L b c z,
    SharedCutWitness k G E T X Y i a R e x q L b c z ∧
      SharedCutSpine k E H T X i a (firstHatTest k G i) e x q L b c z

theorem SharedCutFamily.stationary_leaves (w : SharedCutFamily k E H a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : ∀ i ∈ E, (k i).IsSingular)
    (hh : PcfProject.Stationary H) (hc : ∀ j ∈ H, Order.cof (Iio j) = ℵ₀) :
    ∃ R, PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
      Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R} := by
  classical
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  let _ := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (i) (hi : i ∈ H ∩ StrictLimitPoints H) :
      ∃ R, SharedHighLeaves k G E H i a R := by
    obtain ⟨T,X,e,x,q,L,b,c,z,p⟩ := w.spine h hc hi (firstHatTest k G i)
    obtain ⟨Y,v⟩ := p.trim
    have ht := p.high i (mem_insert i T)
    obtain ⟨R,hR⟩ := v.omit h ht
    exact ⟨R,T,X,Y,e,x,q,L,b,c,z,
      ⟨p.toDoubleRowSource,p.pool,p.countable,ht,v,hR,fun l hl => hs l (p.pool (v.pool hl))⟩,p⟩
  have hS := stationary_inter_isClub hcf hh
    (strictLimitPoints_isClub hcf (stationary_isCofinal hh))
  choose! f hf using aux
  obtain ⟨R,Z,hZ,hz,hR⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω f hS
  refine ⟨R,PcfProject.stationary_mono ?_ hz⟩
  intro i hi
  exact ⟨hZ hi,hc _ (hZ hi).1,(show f i = R from hR hi) ▸ hf i (hZ hi)⟩

end SharedCutStationarity

end InfinitaryCombinatorics.PCF
