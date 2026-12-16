import InfinitaryCombinatorics.PCF.Sh805.PairedColumns
import InfinitaryCombinatorics.PCF.Sh805.StrictLadders

/-!
# A terminal lower bound at the first possible receiving address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section TailImage

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

/-- The source law contains each strict tail below i. -/
def AtTail (a : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ)
    (ν : Cardinal.{u}) : Prop :=
  ∃ V, CutLaw C i V ∧ HasTrueCofinality (frame a V) (length ν)

end TailImage

section TerminalSquareCertificate

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- Both the Fréchet ladder and the ordinary-width representation
are recorded. In particular the former still lies on X below i. -/
def TerminalSquareCertificate (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  k i < τ ∧ Represented (k i) (k i).ord.cof τ ∧ τ ≤ pseudopower (k i) ∧
    ∃ e c, StationRowLadder k X i (fun _ _ => True) (fun _ _ => 0) e c ∧ c 0 = τ

theorem TerminalSquareCertificate.atTail (p : TerminalSquareCertificate k X i τ) :
    AtTail (horizontalRow k 0) X i τ := by
  obtain ⟨_,_,_,e,c,q,rfl⟩ := p
  exact q.read (n := 0) (fun _ => rfl)

theorem CutLaw.square_terminal (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hgap : ∀ j < i, omegaStep (k j) < k i) :
    ∃ ν ≤ τ, (ν = τ ∨ omegaSquareStep (k i) < ν) ∧ TerminalSquareCertificate k X i ν := by
  obtain ⟨e,c,p,hr,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) (v := fun _ _ => 0) (β := fun _ => τ) h hi
    (fun _ => U.eventually_of_forall (fun _ => trivial)) (fun _ => ht) hgap
  exact ⟨c 0,(hr 0).1,(hr 0).2,(p.regular_over h 0).2,
    (hrep 0).1,(hrep 0).2,e,c,p,rfl⟩

end TerminalSquareCertificate

section CountableSiteRows

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)}

theorem station_constant_nat (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (A : Point δ → ℕ → Prop)
    (hA : ∀ j ∈ E, ∃ n, A j n) :
    ∃ n, ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ j ∈ T, A j n := by
  classical
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  let _ := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose! f hf using hA
  obtain ⟨n,T,hT,ht,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω f hs
  exact ⟨n,T,hT,ht,fun j hj => (show f j = n from he hj) ▸ hf j (hT hj)⟩

end CountableSiteRows

section CutHatLevel

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.single_hat_of_short (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hl : τ < finStep (omegaStep (k i)) (n+1))
    (hi : ∀ r ≥ n, (i,r+1) ∈ G (horizontalRow k 0 i)) :
    U.Eventually fun j => (j,n+1) ∈ G (horizontalRow k 0 i) := by
  obtain ⟨m,hm,rfl⟩ := h.short_level q hd w ht hl
  exact U.eventually_mono (h.row_hat w.ultra ht)
    fun _ hj => h.system.transitive _ _ (hi _ hm) hj

end CutHatLevel

section CutHatDuality

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.short_hat_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (hn : 0 < n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hi : ∀ r ≥ n, (i,r+1) ∈ G (horizontalRow k 0 i)) :
    τ < finStep (omegaStep (k i)) (n+1) ↔
      U.Eventually fun j => (j,n+1) ∈ G (horizontalRow k 0 i) := by
  refine ⟨fun hh => h.single_hat_of_short q hd w ht hh hi,fun hh => ?_⟩
  have hl : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  exact (h.hats_ceiling w.ultra ht (U.eventually_mono hh fun _ hj => ⟨0,hj⟩)).trans_lt hl

end CutHatDuality

section FirstBlockExit

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

structure FirstBlockExit (k : Point δ → Cardinal.{u}) (i j : Point δ) : Prop where
  exits : omegaStep (k i) ≤ k j
  least : ∀ t, omegaStep (k i) ≤ k t → j ≤ t

theorem FirstBlockExit.above (w : FirstBlockExit k i j) (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (v : U.IsUltrafilterDual) (he : U.Eventually (· ∈ E))
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hh : finStep (omegaStep (k i)) (n+1) ≤ τ) :
    finStep (k j) (n+1) ≤ τ := by
  rcases lt_or_ge τ μ with hl|hl
  · obtain ⟨t,rfl⟩ := q.rows n τ hl
      ⟨U,v,fun hs => v.not_small_and_compl_small _ ⟨hs,he⟩,ht⟩
    have ht' : omegaStep (k i) ≤ k t := by
      by_contra! hy
      have hlo : finStep (k t) (n+1) < omegaStep (k i) :=
        finStep_lt hy (omegaStep_singular (h.aleph i)) _
      exact hlo.not_ge ((lt_finStep_succ _ n).le.trans hh)
    exact (finStep_strictMono_base _).monotone (h.strict.monotone (w.least t ht'))
  exact (finStep_lt (h.below j) h.singular _).le.trans hl

end FirstBlockExit

section TerminalExitFloor

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem FirstBlockExit.terminal_floor (w : FirstBlockExit k i j)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (u : CutLaw E i U) (v : FullRowsOn k U i a τ) :
    horizontalRow k 0 j ≤ τ := by
  obtain ⟨ν,hν,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h.aleph (t,0)) u.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv v.1 ▸ hν
  apply Order.succ_le_of_lt
  refine lt_of_le_of_ne ?_ fun he => (omegaStep_singular (h.aleph j)).not_isRegular (he.symm ▸ hτ)
  by_contra! hn
  obtain ⟨n,hn⟩ := below_omegaStep hn
  obtain ⟨ρ,hρ,ht,hl⟩ := v.2.2 (max n a) (le_max_right _ _)
  have lb := w.above h q u.ultra (U.eventually_mono u.sites fun _ ht => ht.1) ht hl
  exact hn.not_ge (((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_left n a))).trans (lb.trans hρ))

theorem TraceColumn.exit_floor (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ lateFront k E) (he : FirstBlockExit k i j) :
    horizontalRow k 0 j ≤ p i := by
  obtain ⟨U,a,u,_,τ,ht⟩ := lateFront.mem_iff.mp hi
  exact (he.terminal_floor h w.toTracePlateau u ht).trans_eq (unique_tcf _ ht.1 (z.read w h u))

end TerminalExitFloor

section TerminalExitCertificate

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TraceColumn.certificate (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) (hω : Order.cof (Iio i) = ℵ₀) :
    TerminalSquareCertificate k E i (p i) := by
  have gap (j) (hj : j < i) : omegaStep (k j) < k i := by
    obtain ⟨t,ht,hjt,hti⟩ := hi.2 j hj
    exact (omegaStep_le (h.strict hjt) (w.singular t ht)).trans_lt (h.strict hti)
  obtain ⟨ν,_,_,hv⟩ := (z.active i hi).square_terminal h hω (z.reads i) gap
  obtain ⟨U,u,ht⟩ := hv.atTail
  exact (unique_tcf _ ht (z.read w h u)) ▸ hv

end TerminalExitCertificate

section TerminalColumnPair

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.swap (z : TerminalColumnPair k μ G E T D d b p q) :
    TerminalColumnPair k μ G T E D b d q p :=
  ⟨z.right,z.left,z.right_read,z.left_read,z.club,
    fun _ hi => ⟨(z.limits hi).2,(z.limits hi).1⟩,
    fun _ hi => (z.apart _ hi).symm,z.backward,z.forward⟩

end TerminalColumnPair

section ColumnPairReadings

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}

theorem TerminalColumnPair.exact (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ T ∩ D) :
    q i = horizontalRow k 0 i ∧ omegaStep (omegaStep (k i)) < p i ∧
      TerminalSquareCertificate k E i (p i) ∧
      ∀ j, FirstBlockExit k i j → horizontalRow k 0 j ≤ p i := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  have hl := z.limits hi.2
  exact ⟨y.own z.right h hi.1 hl.2,x.high z.left h (z.forward hi),
    x.certificate z.left h hl.1 (z.right.countable _ hi.1),
    fun _ hj => x.exit_floor z.left h (z.forward hi) hj⟩

end ColumnPairReadings

end InfinitaryCombinatorics.PCF
