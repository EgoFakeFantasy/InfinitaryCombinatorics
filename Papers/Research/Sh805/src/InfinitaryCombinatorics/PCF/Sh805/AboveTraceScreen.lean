import InfinitaryCombinatorics.PCF.Sh805.HeightLawFamily

/-!
# A finite band detects true readout over a cofinal proper law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.top_screen (h : CutRowData k μ G C)
    (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually (fun x => ξ < k (z x).1)) (r : ℕ) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) ↔
      L.Eventually (fun x => LabelScreen G μ (finStep μ (r+1)) (z x)) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  rw [h.system.readout_iff hr (fun t => h.pair_small.trans_lt (hp t))
    (fun t => hs.trans_lt (hp t)) hl z]
  constructor
  · rintro ⟨he,ha⟩
    have hb := eventually_lower_finStep (P := fun x ν => z x ∉ G ν)
      ha (finStep_lt_omegaStep μ (r+1))
    exact L.eventually_and he hb
  intro he
  refine ⟨L.eventually_mono he (fun _ hx => hx.1),?_⟩
  intro ν hn
  rcases lt_trichotomy ν μ with hv|rfl|hv
  · exact L.eventually_mono (hc _ hv) fun x hx hh =>
      ((hx.trans (base_lt_horizontalRow k (z x).2 (z x).1))).not_ge
        ((h.system.generates _).le hr hh)
  · rw [h.system.empty _ (fun hz => h.singular.not_isRegular hz.1)]
    exact L.eventually_of_forall fun _ => notMem_empty _
  exact L.eventually_mono he fun _ hx => hx.2 _ hv hn

end InfinitaryCombinatorics.PCF

/-!
# Each fixed genuine hat agrees with its terminal test at late heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.hat_limit (h : CutRowData k μ G C) (j : Point δ) (ν : Cardinal.{u}) :
    ∃ d : ℕ, ∀ n ≥ d, (j,n+1) ∈ G ν ↔ (j,0) ∈ G ν := by
  classical
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph (fun i => (mk_ord_toType δ).trans_lt (h.large i))
  by_cases he : (j,0) ∈ G ν
  · obtain ⟨d,hd⟩ := omegaStep_tail (h.aleph j) hr hp (h.vertical j)
      (r := fun n => (j,n+1)) (fun _ => rfl) (h.system.generates _)
    exact ⟨d,fun n hn => ⟨fun _ => he,fun _ => h.system.transitive _ (j,0) he (hd n hn)⟩⟩
  have ha : ∃ d : ℕ, ∀ n ≥ d, (j,n+1) ∉ G ν := by
    by_contra! ho
    apply he
    apply (h.system.closed _).subset
    exact omegaStep_support (h.aleph j) hr (h.vertical j)
      (r := fun n => (j,n+1)) (fun _ => rfl) ho
  obtain ⟨d,hd⟩ := ha
  exact ⟨d,fun n hn => iff_of_false (hd n hn) he⟩

end InfinitaryCombinatorics.PCF

/-!
# At each site take a finite maximum of the necessary height floors
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.hat_list (h : CutRowData k μ G C) (j : Point δ) (r : ℕ) :
    ∃ d : ℕ, ∀ n ≥ d, ∀ s < r,
      (j,n+1) ∈ G (finStep μ (s+1)) ↔ (j,0) ∈ G (finStep μ (s+1)) := by
  induction r with
  | zero => exact ⟨0,fun _ _ _ h' => (Nat.not_lt_zero _ h').elim⟩
  | succ r ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := h.hat_limit j (finStep μ (r+1))
    refine ⟨max d e,?_⟩
    intro n hn s hs
    rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|ht
    · exact he n ((le_max_right _ _).trans hn)
    exact hd n ((le_max_left _ _).trans hn) s ht

theorem CutRowData.screen_limit (h : CutRowData k μ G C) (j : Point δ) (r : ℕ) :
    ∃ d : ℕ, ∀ n ≥ d, LabelScreen G μ (finStep μ (r+1)) (j,n+1) ↔
      LabelScreen G μ (finStep μ (r+1)) (j,0) := by
  obtain ⟨d,hd⟩ := h.hat_list j (r+1)
  refine ⟨d,?_⟩
  intro n hn
  refine and_congr (hd n hn r (Nat.lt_succ_self _)) ?_
  refine forall_congr' fun ν => forall_congr' fun hv => forall_congr' fun hu => ?_
  obtain ⟨s,rfl⟩ := mem_finStep_interval hv (le_of_lt hu)
  exact not_congr (hd n hn s s.isLt)

end InfinitaryCombinatorics.PCF

/-!
# Same-law equivalence on arbitrary moving slots above a site-dependent floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

def TerminalGate (G : Cardinal.{u} → Set (Point δ × ℕ))
    (μ : Cardinal.{u}) (r : ℕ) (f : Point δ → ℕ) : Prop :=
  ∀ j, ∀ n ≥ f j, LabelScreen G μ (finStep μ (r+1)) (j,n+1) ↔
    LabelScreen G μ (finStep μ (r+1)) (j,0)

theorem CutRowData.gate (h : CutRowData k μ G C) (r : ℕ) :
    ∃ f, TerminalGate G μ r f := by
  choose f hf using fun j => h.screen_limit j r
  exact ⟨f,hf⟩

theorem TerminalGate.exchange (q : TerminalGate G μ r f) (h : CutRowData k μ G C)
    (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually (fun x => ξ < k (z x).1))
    (hh : L.Eventually fun x => (z x).2 = 0 ∨ f (z x).1 < (z x).2) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) ↔
      HasTrueCofinality (frame (horizontalRow k 0)
        (L.pushforward (Prod.fst ∘ z))) (length (finStep μ (r+1))) := by
  have hp : (L.pushforward (Prod.fst ∘ z)).IsProper := fun ht => hl ht
  have he (x : X) (hx : (z x).2 = 0 ∨ f (z x).1 < (z x).2) :
      LabelScreen G μ (finStep μ (r+1)) (z x) ↔
        LabelScreen G μ (finStep μ (r+1)) ((z x).1,0) := by
    generalize z x = t at *
    rcases t with ⟨j,_|n⟩
    · rfl
    exact q j n (Nat.le_of_lt_succ (hx.resolve_left (Nat.succ_ne_zero _)))
  have hterm := h.top_screen (L := L.pushforward (Prod.fst ∘ z))
    (z := fun j => (j,0)) (mk_ord_toType δ).le hp hc r
  rw [h.top_screen hs hl hc r]
  refine Iff.trans ?_ hterm.symm
  constructor
  · intro hw
    exact L.eventually_mono (L.eventually_and hh hw) fun x hx => (he x hx.1).mp hx.2
  intro hw
  exact L.eventually_mono (L.eventually_and hh
    (show L.Eventually (fun x => LabelScreen G μ (finStep μ (r+1)) ((z x).1,0)) from hw))
      fun x hx => (he x hx.1).mpr hx.2

end InfinitaryCombinatorics.PCF

/-!
# Cofinal prescribed graphs suffice without changing the base law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalGate.graph (q : TerminalGate G μ r f) (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (g : Point δ → ℕ) (hg : V.Eventually fun j => f j ≤ g j) :
    HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1))) ↔
      HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  exact q.exchange (L := V) (z := fun j => (j,g j+1)) h (mk_ord_toType δ).le hv hc
    (V.eventually_mono hg fun _ hj => Or.inr (Nat.lt_succ_of_le hj))

theorem CutRowData.cofinal_graph_test (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j) (r : ℕ) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) ↔
      ∀ b : Point δ → ℕ, ∃ g : Point δ → ℕ, (V.Eventually fun j => b j ≤ g j) ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1))) := by
  obtain ⟨f,hf⟩ := h.gate r
  constructor
  · intro ht b
    refine ⟨fun j => max (b j) (f j),V.eventually_of_forall fun _ => le_max_left _ _,?_⟩
    exact (hf.graph h hv hc _ (V.eventually_of_forall fun _ => le_max_right _ _)).mpr ht
  intro h'
  obtain ⟨g,hg,ht⟩ := h' f
  exact (hf.graph h hv hc g hg).mp ht

end InfinitaryCombinatorics.PCF

/-!
# One stationary trace, one common floor, one genuine finite successor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

structure TerminalPlateau (G : Cardinal.{u} → Set (Point δ × ℕ)) (μ : Cardinal.{u})
    (T : Set (Point δ)) (r d : ℕ) : Prop where
  stationary : PcfProject.Stationary T
  terminal : ∀ j ∈ T, LabelScreen G μ (finStep μ (r+1)) (j,0)
  late : ∀ j ∈ T, ∀ n ≥ d, LabelScreen G μ (finStep μ (r+1)) (j,n+1)

theorem CutRowData.plateau (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (hr : finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0)
      ((pointNS hd h.uncountable).localize (· ∈ E))) :
    ∃ T ⊆ E, ∃ d, TerminalPlateau G μ T r d := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨U,hU,he,ht⟩ := hr
  have hu (ξ) (hξ : ξ < μ) : U.Eventually (fun j => ξ < k j) := by
    obtain ⟨j,hj⟩ := hc ξ hξ
    exact he _ ⟨_,PcfProject.isClub_Ici j,fun t ht' hn => hn.1 (hj.trans_le (h.strict.monotone ht'))⟩
  let A := {j ∈ E | LabelScreen G μ (finStep μ (r+1)) (j,0)}
  have hA : U.Eventually (· ∈ A) :=
    U.eventually_and (he _ ⟨_,IsClub.univ,fun _ _ hx => hx.1 hx.2⟩)
      ((h.top_screen (z := fun j => (j,0)) (mk_ord_toType δ).le hU.1 hu r).mp ht)
  have hs : PcfProject.Stationary A := by
    intro D hD
    by_contra hh
    have huD : U.Eventually (· ∈ D) := he _ ⟨_,hD,fun _ hx hn => hn.1 hx⟩
    exact hU.1.not_eventually_of_forall_not
      (fun j hj => hh ⟨j,hj⟩) (U.eventually_and hA huD)
  obtain ⟨g,hg⟩ := h.gate r
  obtain ⟨d,T,hT,hs,hg'⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hs
  refine ⟨T,fun _ hj => (hT hj).1,d,hs,fun _ hj => (hT hj).2,?_⟩
  intro j hj n hn
  exact (hg j n ((show g j = d from hg' hj).trans_le hn)).mpr (hT hj).2

end InfinitaryCombinatorics.PCF

/-!
# Simultaneous truth on every cofinal proper law using only active slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.read (q : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hs : #X ≤ δ) (hl : L.IsProper)
    (hc : ∀ ξ < μ, L.Eventually fun x => ξ < k (z x).1)
    (ht : L.Eventually fun x => (z x).1 ∈ T)
    (he : L.Eventually fun x => (z x).2 = 0 ∨ d < (z x).2) :
    HasTrueCofinality (frame (rowArray k ∘ z) L) (length (finStep μ (r+1))) := by
  rw [h.top_screen hs hl hc r]
  refine L.eventually_mono (L.eventually_and ht he) ?_
  intro x hx
  generalize z x = t at *
  rcases t with ⟨j,_|n⟩
  · exact q.terminal j hx.1
  exact q.late j hx.1 n (Nat.le_of_lt_succ (hx.2.resolve_left (Nat.succ_ne_zero _)))

theorem TerminalPlateau.fixed (q : TerminalPlateau G μ T r d) (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (ht : V.Eventually (· ∈ T)) {m : ℕ} (hm : m = 0 ∨ d < m) :
    HasTrueCofinality (frame (horizontalRow k m) V) (length (finStep μ (r+1))) :=
  q.read (z := fun j => (j,m)) h (mk_ord_toType δ).le hv hc ht (V.eventually_of_forall fun _ => hm)

end InfinitaryCombinatorics.PCF

/-!
# Unbounded fixed-height agreement returns to the original terminal row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.return_of_screens (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (hs : V.Eventually fun j => ∀ b : ℕ, ∃ n ≥ b,
      LabelScreen G μ (finStep μ (r+1)) (j,n+1)) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  apply (h.top_screen (z := fun j => (j,0)) (mk_ord_toType δ).le hv hc r).mpr
  refine V.eventually_mono hs ?_
  intro j hj
  obtain ⟨d,hd⟩ := h.screen_limit j r
  obtain ⟨n,hn,ht⟩ := hj d
  exact (hd n hn).mp ht

theorem CutRowData.countable_return (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (hσ : ∀ A : ℕ → Point δ → Prop, (∀ n, V.Eventually (A n)) →
      V.Eventually (fun j => ∀ n, A n j))
    (hh : ∀ n, ∃ g : Point δ → ℕ, (V.Eventually fun j => n ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1)))) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  choose g hg ht using hh
  have he (n : ℕ) : V.Eventually fun j => n ≤ g n j ∧
      LabelScreen G μ (finStep μ (r+1)) (j,g n j + 1) :=
    V.eventually_and (hg n) ((h.top_screen (z := fun j => (j,g n j + 1))
      (mk_ord_toType δ).le hv hc r).mp (ht n))
  apply h.return_of_screens hv hc
  exact V.eventually_mono (hσ _ he) fun j hj n => ⟨g n j,hj n⟩

end InfinitaryCombinatorics.PCF

/-!
# The localized club law supplies the exact countable and cofinal interfaces
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem global_trace_proper (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ht : PcfProject.Stationary T) : ((pointNS hd hu).localize (· ∈ T)).IsProper :=
  (Ideal.localize_isProper_iff _ _).mpr
    (fun h' => (nonstationary_iff_not_stationary T).mp h' ht)

theorem CutRowData.trace_cofinal (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (T : Set (Point δ)) :
    ∀ ξ < μ, ((pointNS hd h.uncountable).localize (· ∈ T)).Eventually fun j => ξ < k j := by
  intro ξ hξ
  obtain ⟨j,hj⟩ := hc _ hξ
  exact ⟨_,PcfProject.isClub_Ici j,fun t ht hn => hn.1 (hj.trans_le (h.strict.monotone ht))⟩

theorem global_trace_countable (hd : δ.IsRegular) (hu : ℵ₀ < δ) (T : Set (Point δ))
    (A : ℕ → Point δ → Prop) (hA : ∀ n, ((pointNS hd hu).localize (· ∈ T)).Eventually (A n)) :
    ((pointNS hd hu).localize (· ∈ T)).Eventually (fun j => ∀ n, A n j) := by
  have hs (n : ℕ) : ∃ D, IsClub D ∧ ClubAvoids {j | ¬ A n j ∧ j ∈ T} D := hA n
  choose D hD hh using hs
  refine ⟨_,cut_countable_club hd hu hD,?_⟩
  intro j hj hn
  exact hn.1 fun n => not_not.mp fun h' => hh n j (mem_iInter.mp hj n) ⟨h',hn.2⟩

end InfinitaryCombinatorics.PCF

/-!
# An exact finite-successor criterion using only cofinally many fixed original rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.over_trace (q : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (n : ℕ) (hn : d ≤ n) :
    HasTrueCofinality (frame (horizontalRow k (n+1)) ((pointNS hd h.uncountable).localize (· ∈ T)))
      (length (finStep μ (r+1))) :=
  q.fixed h (global_trace_proper hd h.uncountable q.stationary)
    (h.trace_cofinal hd hc T) ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
    (Or.inr (Nat.lt_succ_of_le hn))

theorem CutRowData.plateau_iff (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (E : Set (Point δ)) (r : ℕ) :
    finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0) ((pointNS hd h.uncountable).localize (· ∈ E)) ↔
      ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ b : ℕ, ∃ n ≥ b,
        HasTrueCofinality (frame (horizontalRow k (n+1))
          ((pointNS hd h.uncountable).localize (· ∈ T))) (length (finStep μ (r+1))) := by
  constructor
  · intro hr
    obtain ⟨T,hT,d,f⟩ := h.plateau hd hc hr
    exact ⟨T,hT,f.stationary,fun b => ⟨max b d, le_max_left _ _,
      f.over_trace h hd hc _ (le_max_right _ _)⟩⟩
  rintro ⟨T,hT,hs,ha⟩
  let J := (pointNS hd h.uncountable).localize (· ∈ T)
  have hp := global_trace_proper hd h.uncountable hs
  have ht : HasTrueCofinality (frame (horizontalRow k 0) J) (length (finStep μ (r+1))) := by
    apply h.countable_return hp (h.trace_cofinal hd hc T)
      (global_trace_countable hd h.uncountable T)
    intro b
    obtain ⟨n,hn,h'⟩ := ha b
    exact ⟨fun _ => n,J.eventually_of_forall (fun _ => hn),h'⟩
  obtain ⟨V,hV,he⟩ := exists_ultrafilterDual_ideal_extending J hp
  have hf : ((pointNS hd h.uncountable).localize (· ∈ E)).Le J := by
    intro A hA
    exact (pointNS hd h.uncountable).subset_small hA fun _ hj => ⟨hj.1,hT hj.2⟩
  have hw := h.reading 0
  exact ⟨V,hV,Ideal.le_trans hf he,
    (tcf_iff_on_extensions hw.regular (J.eventually_of_forall hw.prog) hp).mp ht V hV he⟩

end InfinitaryCombinatorics.PCF

/-!
# Every compatible cut lift can be tested at the same positive source trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem ClubReservoir.trace_lift (w : ClubReservoir E P) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) :
    ∃ K : Ideal (CutFiber P), K.IsProper ∧ (cutFiberIdeal P hd hu).Le K ∧
      (pressureIdeal P hd hu).Le (K.pushforward CutFiber.site) ∧
      K.fubini CutFiber.law = (pointNS hd hu).localize (· ∈ T) := by
  apply w.proper_source hd hu (global_trace_proper hd hu hs)
  exact fun _ hx => (pointNS hd hu).subset_small hx fun _ hj => ⟨hj.1,ht hj.2⟩

theorem ClubReservoir.trace_sites (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hle : (cutFiberIdeal P hd hu).Le K)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∀ ξ < μ, (K.fubini CutFiber.law).Eventually (fun j => ξ < k j) := by
  have hl := fubini_above hle CutFiber.law
  rw [w.law hd hu] at hl
  exact fun _ hh => hl _ (h.trace_cofinal hd hc E _ hh)

end InfinitaryCombinatorics.PCF

/-!
# Allow the row choice to depend on the entire site and inner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.address (u : TerminalPlateau G μ T r d)
    (q : AddressTable k μ D p) (hD : IsClub D) (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (hp : K.IsProper)
    (hl : (cutFiberIdeal P hd h.uncountable).Le K) (ht : (K.fubini CutFiber.law).Eventually (· ∈ T))
    (hm : K.Eventually fun x => d ≤ m x) :
    HasTrueCofinality (frame (addressValue k μ) (K.pushforward fun x => p x (m x)))
      (length (finStep μ (r+1))) := by
  have hq := (q.moving hD w.toClubPressure h hd m).extend hl
  apply (hq.proper_iff hp).mp
  apply u.read (z := id) h h.pair_small (hq.proper hp)
  · exact w.trace_sites hd h.uncountable hl h hc
  · exact ht
  exact K.eventually_mono hm fun x hx => x.law.eventually_of_forall fun _ =>
    Or.inr (Nat.lt_succ_of_le hx)

theorem TerminalPlateau.fiber_terminal (u : TerminalPlateau G μ T r d)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (hp : K.IsProper)
    (hl : (cutFiberIdeal P hd h.uncountable).Le K) (ht : (K.fubini CutFiber.law).Eventually (· ∈ T)) :
    HasTrueCofinality (frame (horizontalRow k 0) (K.fubini CutFiber.law))
      (length (finStep μ (r+1))) := by
  have hpro : (K.fubini CutFiber.law).IsProper := fun hs =>
    hp.not_eventually_of_forall_not (P := fun x => x.law.Small (fun _ => True))
      (fun x => (x.cut w.toClubPressure).ultra.1) hs
  exact u.fixed h hpro (w.trace_sites hd h.uncountable hl h hc) ht (Or.inl rfl)

end InfinitaryCombinatorics.PCF

/-!
# A local reading supported on the plateau is below the global base or exactly the target
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.local_value (u : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hv : V.IsProper) (he : V.Eventually (· ∈ T))
    (hn : n = 0 ∨ d < n)
    (ht : HasTrueCofinality (frame (horizontalRow k n) V) (length τ)) :
    τ < μ ∨ τ = finStep μ (r+1) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hs (j : Point δ) (hj : j ∈ T) : LabelScreen G μ (finStep μ (r+1)) (j,n) := by
    cases n with
    | zero => exact u.terminal j hj
    | succ m => exact u.late j hj m (Nat.le_of_lt_succ (hn.resolve_left (Nat.succ_ne_zero _)))
  obtain ⟨hm,hl⟩ := (h.system.readout_iff hr (fun t => h.pair_small.trans_lt (hp t))
    (fun t => (mk_ord_toType δ).trans_lt (hp t)) hv (fun j => (j,n))).mp ht
  rcases lt_or_ge τ μ with hh|hh
  · exact Or.inl hh
  have hμ : μ < τ := lt_of_le_of_ne hh (fun h' =>
    h.singular.not_isRegular (h' ▸ true_length_regular (h.reading n).regular hv ht))
  refine Or.inr (le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_))
  · intro hh'
    exact hv.not_eventually_of_forall_not (fun j hj => hj.2 (hs j hj.1).1)
      (V.eventually_and he (hl _ hh'))
  intro hh'
  exact hv.not_eventually_of_forall_not (fun j hj => (hs j hj.1).2 _ hμ hh' hj.2)
    (V.eventually_and he hm)

theorem TerminalPlateau.late_label (u : TerminalPlateau G μ T r d)
    (q : AddressTable k μ D p') (h : CutRowData k μ G C)
    {x : CutFiber (HighContact k E a)} (hx : x ∈ fiberRegion (HighContact k E a) D)
    (ht : x.law.Eventually (· ∈ T)) (hn : max a d ≤ n) :
    (∃ j, p' x n = .inl (j,n) ∧ x.site < j ∧ omegaStep (k x.site) ≤ k j) ∨
      p' x n = .inr (ULift.up r) := by
  rcases q.late h hx n ((le_max_left _ _).trans hn) with ho|⟨t,_,he⟩
  · exact Or.inl ho
  have hl := u.local_value h x.valid.1.ultra.1 ht
    (Or.inr (Nat.lt_succ_of_le ((le_max_right _ _).trans hn))) (q x hx n).2
  rw [he] at hl
  have hs : finStep μ (t+1) = finStep μ (r+1) := hl.resolve_left (lt_finStep_succ μ t).not_gt
  have e := Nat.succ.inj ((finStep_strictMono μ).injective hs)
  exact Or.inr (e ▸ he)

end InfinitaryCombinatorics.PCF

/-!
# Either a genuine finite plateau or all terminal readings exceed the omega block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

def AboveGlobalOmega (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (E : Set (Point δ))
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Prop :=
  ∀ τ ∈ ReadingSet (horizontalRow k 0) ((pointNS hd hu).localize (· ∈ E)), omegaStep μ < τ

theorem CutRowData.top_alternatives (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (E : Set (Point δ)) :
    (∃ T ⊆ E, ∃ r d, TerminalPlateau G μ T r d) ∨ AboveGlobalOmega k μ E hd h.uncountable := by
  by_cases he : ∃ r, finStep μ (r+1) ∈ ReadingSet (horizontalRow k 0)
      ((pointNS hd h.uncountable).localize (· ∈ E))
  · obtain ⟨r,hr⟩ := he
    obtain ⟨T,hT,d,q⟩ := h.plateau hd hc hr
    exact Or.inl ⟨T,hT,r,d,q⟩
  right
  rintro τ hh
  obtain ⟨V,hV,hs,ht⟩ := hh
  choose f _ h' using fun m => (h.reading m).realize hV
  have hE : V.Eventually (· ∈ E) := hs _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  have hv : GlobalScoreLaw k E V f :=
    ⟨hV,hE,fun _ hD => hs _ ⟨_,hD,fun _ hj hh => hh.1 hj⟩,h'⟩
  have hl : μ < τ := unique_tcf _ (h' 0) ht ▸ hv.above h h.singular hc 0
  refine lt_of_le_of_ne (le_of_not_gt ?_) fun eq =>
    (omegaStep_singular h.singular.aleph0_le).not_isRegular
      (eq.symm ▸ true_length_regular (h.reading 0).regular hV.1 ht)
  intro hh'
  obtain ⟨m,hm⟩ := below_omegaStep hh'
  obtain ⟨r,rfl⟩ := mem_finStep_interval hl hm.le
  exact he ⟨r.val,V,hV,hs,ht⟩

end InfinitaryCombinatorics.PCF

/-!
# One club deletes every finite top reading from terminal stations
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem AboveGlobalOmega.clear {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ j ∈ E ∩ D, ∀ n, (j,0) ∉ G (finStep μ (n+1)) := by
  let J := (pointNS hd h.uncountable).localize (· ∈ E)
  let R (n : ℕ) (j : Point δ) := (j,0) ∉ G (finStep μ (n+1))
  have he (n : ℕ) : J.Eventually (R n) := by
    rw [Ideal.eventually_iff_forall_ultrafilterDual_extension]
    intro V hV hv
    obtain ⟨τ,_,ht⟩ := (h.reading 0).realize hV
    have hu : finStep μ (n+1) < τ :=
      (finStep_lt_omegaStep μ (n+1)).trans (p₀ _ ⟨V,hV,hv,ht⟩)
    have hp (t : Point δ × ℕ) : δ < rowArray k t :=
      (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
    exact ((h.system.readout_iff (rowArray_regular h.aleph)
      (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
      hV.1 (fun j => (j,0))).mp ht).2 _ hu
  obtain ⟨D,hD,hh⟩ := global_trace_countable hd h.uncountable E R he
  exact ⟨D,hD,fun j hj => not_not.mp fun hn => hh j hj.2 ⟨hn,hj.1⟩⟩

end InfinitaryCombinatorics.PCF
