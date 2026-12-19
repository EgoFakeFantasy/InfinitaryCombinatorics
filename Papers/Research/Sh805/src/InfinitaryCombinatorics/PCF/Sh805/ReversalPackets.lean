import InfinitaryCombinatorics.PCF.Sh805.AddressReversal

/-!
# A common selection for the original finite-height tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section ReversePass

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

theorem CutRowData.array_small (h : CutRowData k μ G C) (hA : #A ≤ δ)
    (y : Point δ × ℕ) : #A < rowArray k y :=
  hA.trans_lt ((h.large y.1).trans (base_lt_horizontalRow k y.2 y.1))

theorem CutRowData.floor_of_read (h : CutRowData k μ G C) (hA : #A ≤ δ)
    (hp : J'.IsProper) (p : A → Point δ × ℕ)
    (ht : HasTrueCofinality (frame (rowArray k ∘ p) J') (length (finStep (k i) (r₀+1)))) :
    J'.Eventually fun x => FloorPass (k i) G r₀ (p x) := by
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.array_small hA) hp p).mp ht
  refine J'.eventually_mono (J'.eventually_and hw.1 (eventually_below_finStep
    (χ := k i) (P := fun x ν => p x ∉ G ν) hw.2 r₀)) ?_
  exact fun _ hx => ⟨hx.1,fun n hn => hx.2 n hn (finStep_strictMono _ (Nat.succ_lt_succ hn))⟩

theorem CutRowData.row_floor_matrix (h : CutRowData k μ G C) (hs : (k i).IsSingular) :
    FloorMatrix (k i) (rowArray k) G (fun r => (i,r+1)) :=
  ⟨hs,h.vertical i,rowArray_regular h.aleph,rowArray_progressive h.aleph h.size,h.system,
    fun _ => rfl⟩

end ReversePass

section ReverseGate

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

theorem CutLaw.packet_budget (w : CutLaw E i U) (hi : Order.cof (Iio i) = ℵ₀)
    (P₀ : ℕ → Point δ → Prop) (h : ∀ m, U.Eventually (P₀ m)) :
    ∃ g, HeightDiverges U g ∧ U.Eventually fun j => ∀ m < g j, P₀ m j := by
  obtain ⟨e,he,hc⟩ := site_sequence hi
  let Z : Set (Point δ × ℕ) := {x | ¬P₀ (x.2-1) x.1 ∨ x.1 ≤ e (x.2-1)}
  have hz : U.Eventually (· ∈ (floorSites Z 0)) := by
    refine U.eventually_mono w.sites ?_
    intro j hj
    obtain ⟨m,hm⟩ := hc j hj.2
    exact ⟨m,Nat.zero_le _,Or.inr hm⟩
  have hw (m : ℕ) (_ : 0 ≤ m) : U.Eventually fun j => (j,m+1) ∉ Z := by
    apply U.eventually_mono (U.eventually_and (h m) (w.finalSeg _ (he m)))
    exact fun _ hj hz => hz.elim (fun hn => hn hj.1) (fun hle => hj.2.not_ge hle)
  obtain ⟨g,hg,hg'⟩ := first_floor_hit hz hw
  exact ⟨g,hg,U.eventually_mono hg' fun _ hj m hm => Classical.byContradiction
    (fun hn => hj.2 m (Nat.zero_le _) hm (Or.inl hn))⟩

theorem CutLaw.base_trace (w : CutLaw E i U) (h : CutRowData k μ G C) :
    ∀ ρ < k i, U.Eventually fun j => ρ < k j := by
  intro ρ hρ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) w.strict_limit)
  obtain ⟨j,hj,hk⟩ := h.continuous i hi ρ hρ
  exact U.eventually_mono (w.finalSeg _ hj) fun _ hx => hk.trans (h.strict hx)

end ReverseGate

section DoubleRejection

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

def DoubleRejection (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (n : ℕ) (x : Point δ × ℕ) : Prop :=
  x ∉ cutHats k G i ∧ ∀ q < n, x ∉ G (finStep (omegaStep (k i)) (q+1))

theorem DelayedReading.centre {r₀ : ℕ} (v : DelayedReading k W s i U n r₀ ν)
    (hn : 0 < n) (h : CutRowData k μ G C) (w : CutLaw T i U) :
    U.Eventually fun j => DoubleRejection k G i n (j,n+1) := by
  have htop : horizontalRow k 0 i < ν := by
    exact (finStep_strictMono (omegaStep (k i)) (Nat.succ_lt_succ hn)).trans_le v.large
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size)
    (h.array_small (show #(Point δ) ≤ δ from (mk_ord_toType _).le))
    w.ultra.1 (fun j => (j,n+1))).mp v.direct
  have h₁ : U.Eventually fun j => (j,n+1) ∉ cutHats k G i := by
    apply (w.ultra.eventually_or_eventually_not (fun j => (j,n+1) ∈ cutHats k G i)).resolve_left
    exact fun hh => htop.not_ge (h.hats_ceiling w.ultra v.direct hh)
  apply U.eventually_mono (U.eventually_and h₁ (eventually_below_finStep
    (χ := omegaStep (k i)) (P := fun j ξ => (j,n+1) ∉ G ξ) hw.2 n))
  exact fun _ hx => ⟨hx.1,fun q hq =>
    hx.2 q hq ((finStep_strictMono _ (Nat.succ_lt_succ hq)).trans_le v.large)⟩

end DoubleRejection

section DoubleRejectionBound

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

theorem CutRowData.double_bound (h : CutRowData k μ G C)
    (hs : (k i).IsSingular) (hA : #A ≤ δ) (hp : J'.IsProper)
    {y : A → ℕ} (hg : HeightDiverges J' y)
    (hl : ∀ ρ < k i, J'.Eventually fun x => ρ < rowArray k (p x))
    (hz : J'.Eventually fun x => DoubleRejection k G i (y x) (p x))
    (ht : HasTrueCofinality (frame (rowArray k ∘ p) J') (length τ)) :
    omegaStep (omegaStep (k i)) < τ := by
  have hw := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (h.array_small hA) hp p).mp ht
  have hr := true_length_regular (fun x => rowArray_regular h.aleph (p x)) hp ht
  have hχ : k i < τ := by
    rcases lt_trichotomy τ (k i) with h'|h'|h'
    · exact (hp.not_eventually_of_forall_not (fun _ hx =>
        hx.2.not_ge ((h.system.generates _).le (rowArray_regular h.aleph) hx.1))
        (J'.eventually_and hw.1 (hl _ h'))).elim
    · exact (hs.not_isRegular (h' ▸ hr)).elim
    exact h'
  have hm := omegaStep_singular hs.aleph0_le
  have hm' : omegaStep (k i) < τ := by
    rcases lt_trichotomy τ (omegaStep (k i)) with h'|h'|h'
    · obtain ⟨m,hmt⟩ := below_omegaStep h'
      obtain ⟨q,hq⟩ := mem_finStep_interval hχ hmt.le
      subst τ
      exact (hp.not_eventually_of_forall_not (fun _ hx => hx.2.1 ⟨q.val+1,hx.1⟩)
        (J'.eventually_and hw.1 hz)).elim
    · exact (hm.not_isRegular (h' ▸ hr)).elim
    exact h'
  rcases lt_trichotomy τ (omegaStep (omegaStep (k i))) with h'|h'|h'
  · obtain ⟨m,hmt⟩ := below_omegaStep h'
    obtain ⟨q,hq⟩ := mem_finStep_interval hm' hmt.le
    subst τ
    exact (hp.not_eventually_of_forall_not (fun _ hx => hx.2.1.2 q.val hx.2.2 hx.1)
      (J'.eventually_and hw.1 (J'.eventually_and hz (hg q.val)))).elim
  · exact ((omegaStep_singular hm.aleph0_le).not_isRegular (h' ▸ hr)).elim
  exact h'

end DoubleRejectionBound

section ReversalCell

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

def ReversalCell (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (s : ℕ → Point δ → Point δ) (n r : ℕ) (l j : Point δ) : Prop :=
  l < j ∧ j < s n j ∧ s n j < i ∧ omegaStep (k j) ≤ k (s n j) ∧
    FloorPass (k i) G r (l,n+1) ∧ FloorPass (k i) G r (s n j,n+1) ∧
    DoubleRejection k G i n (j,n+1)

theorem DelayedReading.cell (v : DelayedReading k W s i U n r₀ ν)
    (h : CutRowData k μ G C) (w : CutLaw T i U) (hn : 0 < n)
    (u : LateCutKernel k E T a W) :
    U.Eventually fun j => (W j).Eventually fun l => ReversalCell k G i s n r₀ l j := by
  have hp := (mk_ord_toType δ).le
  have hl := h.floor_of_read hp (w.ultra.fubini W u.ultra).1 (i := i) (fun j => (j,n+1))
    v.summed
  have hr := h.floor_of_read hp w.ultra.1 (i := i) (fun j => (s n j,n+1)) v.delayed
  rw [Ideal.fubini_eventually_iff] at hl
  apply U.eventually_mono (U.eventually_and w.sites (U.eventually_and v.addresses
    (U.eventually_and hl (U.eventually_and hr (v.centre hn h w)))))
  intro j hj
  obtain ⟨hj,⟨hj₁,hj₂,hj₃,_⟩,hl,hr,hc⟩ := hj
  exact (W j).eventually_mono ((W j).eventually_and (u.actual j hj.1).1.sites hl)
    fun _ hx => ⟨hx.1.2,hj₁,hj₂,hj₃,hx.2,hr,hc⟩

end ReversalCell

section ReverseSelector

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}

theorem LateCutKernel.selector (v : LateCutKernel k E T a W) (w : CutLaw T i U)
    (hi : Order.cof (Iio i) = ℵ₀) (P₀ : ℕ → Point δ → Point δ → Prop)
    (hp : ∀ m, U.Eventually fun j => (W j).Eventually fun l => P₀ m l j) :
    ∃ B : Point δ → ℕ, HeightDiverges U B ∧ ∃ z : Point δ → Point δ,
      (∀ t < i, U.Eventually fun j => t < z j) ∧ U.Eventually fun j =>
        z j ∈ E ∧ z j < j ∧ ∀ m < B j, P₀ m (z j) j := by
  classical
  obtain ⟨e,he,hc⟩ := site_sequence hi
  let A (m : ℕ) (j : Point δ) := (W j).Eventually fun l => P₀ m l j ∧ e m < l
  have ha (m : ℕ) : U.Eventually (A m) := by
    apply U.eventually_mono (U.eventually_and (hp m) (U.eventually_and w.sites
      (w.finalSeg _ (he m))))
    exact fun j hj => (W j).eventually_and hj.1 ((v.actual j hj.2.1.1).1.finalSeg _ hj.2.2)
  obtain ⟨B,hB,hB'⟩ := w.packet_budget hi A ha
  have aux (j) (hj : j ∈ T ∧ ∀ m < B j, A m j) :
      ∃ l, l ∈ E ∧ l < j ∧ ∀ m < B j, P₀ m l j ∧ e m < l := by
    have hm (q : ℕ) (hq : q ≤ B j) : (W j).Eventually fun l =>
        ∀ m < q, P₀ m l j ∧ e m < l := by
      induction q with
      | zero => exact (W j).eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
      | succ q ih =>
        apply (W j).eventually_mono ((W j).eventually_and (ih (Nat.le_of_succ_le hq)) (hj.2 q hq))
        intro l hl m h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
        · exact hl.1 m h'
        exact hl.2
    by_contra hn
    exact (v.ultra j).1.not_eventually_of_forall_not (fun l hl => hn ⟨l,hl.1.1,hl.1.2,hl.2⟩)
      ((W j).eventually_and (v.actual j hj.1).1.sites (hm _ le_rfl))
  let _ : Nonempty (Point δ) := ⟨i⟩
  choose! z hz using aux
  have hv := U.eventually_mono (U.eventually_and w.sites hB') (fun j hj => hz j ⟨hj.1.1,hj.2⟩)
  refine ⟨B,hB,z,?_,U.eventually_mono hv fun _ hj =>
    ⟨hj.1,hj.2.1,fun m hm => (hj.2.2 m hm).1⟩⟩
  intro t ht
  obtain ⟨m,hm⟩ := hc t ht
  exact U.eventually_mono (U.eventually_and hv (hB m)) fun _ hj =>
    hm.trans_lt (hj.1.2.2 m hj.2).2

end ReverseSelector

section ReversalPacket

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}

structure ReversalPacket (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (E T : Set (Point δ)) (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ)
    (i : Point δ) (U : Ideal (Point δ)) (m r : ℕ → ℕ) (f : ℕ → Cardinal.{u})
    (B : Point δ → ℕ) (z : Point δ → Point δ) : Prop where
  cut : CutLaw T i U
  increasing : ∀ t, t < m t
  fixed : ∀ t, DelayedReading k W s i U (m t) (r t) (f t)
  budget : HeightDiverges U B
  earlier : ∀ t < i, U.Eventually fun j => t < z j
  selected : U.Eventually fun j => z j ∈ E ∧ z j < j ∧
    ∀ t < B j, ReversalCell k G i s (m t) (r t) (z j) j

theorem LateCutKernel.packet (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (u : U ∈ HighContact k T b i)
    (hr : ∀ t, ∃ n ≥ t, ∃ r ν, DelayedReading k W s i U n r ν) :
    ∃ m r f B z, ReversalPacket k G E T W s i U m r f B z := by
  choose m hm r f hv using fun t => hr (t+1)
  have hcell (t : ℕ) := (hv t).cell h u.1 ((Nat.succ_pos t).trans_le (hm t)) v
  obtain ⟨B,hB,z,hz,h⟩ := v.selector u.1 u.2.1
    (fun t => ReversalCell k G i s (m t) (r t)) hcell
  exact ⟨m,r,f,B,z,u.1,hm,hv,hB,hz,h⟩

end ReversalPacket

end InfinitaryCombinatorics.PCF
