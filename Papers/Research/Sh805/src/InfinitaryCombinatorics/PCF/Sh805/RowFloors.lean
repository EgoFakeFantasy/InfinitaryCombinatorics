import InfinitaryCombinatorics.PCF.Sh805.Reservoirs

/-!
# The true cofinality of the least eligible row

The comparison is over the given law on its actual domain.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section SlabScreens

variable {I A : Type u} {U : Ideal I} {g : I → ℕ} {χ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {P : I → Cardinal.{u} → Prop}

theorem eventually_below_finStep (h : ∀ ν < τ, U.Eventually fun j => P j ν) (m : ℕ) :
    U.Eventually fun j => ∀ n < m, finStep χ (n+1) < τ → P j (finStep χ (n+1)) := by
  induction m with
  | zero => exact U.eventually_of_forall fun _ _ hn => (Nat.not_lt_zero _ hn).elim
  | succ m ih =>
    have he : U.Eventually fun j => finStep χ (m+1) < τ → P j (finStep χ (m+1)) := by
      by_cases h' : finStep χ (m+1) < τ
      · exact U.eventually_mono (h _ h') fun _ hj _ => hj
      exact U.eventually_of_forall fun _ hn => (h' hn).elim
    refine U.eventually_mono (U.eventually_and ih he) ?_
    intro j hj n hn hlt
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl|hs
    · exact hj.2 hlt
    exact hj.1 n hs hlt

end SlabScreens

section FloorFibre

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- The domain consists of all stations admitting a hit after the
fixed cutoff. No arbitrary thinning or choice of a sparse subladder. -/
def floorSites (Z : Set (Point δ × ℕ)) (b : ℕ) : Set (Point δ) :=
  {j | ∃ n ≥ b, (j,n+1) ∈ Z}

theorem first_floor_hit {Z : Set (Point δ × ℕ)} {b : ℕ}
    (hh : J.Eventually (· ∈ (floorSites Z b))) (hc : ∀ m ≥ b, J.Eventually fun j => (j,m+1) ∉ Z) :
    ∃ f : Point δ → ℕ, HeightDiverges J f ∧ J.Eventually fun j =>
      (j,f j+1) ∈ Z ∧ ∀ m ≥ b, m < f j → (j,m+1) ∉ Z := by
  classical
  have hs (j) : ∃ n : ℕ, j ∈ floorSites Z b →
      b ≤ n ∧ (j,n+1) ∈ Z ∧ ∀ m ≥ b, m < n → (j,m+1) ∉ Z := by
    by_cases he : ∃ n ≥ b, (j,n+1) ∈ Z
    · exact ⟨Nat.find he,fun _ => ⟨(Nat.find_spec he).1,(Nat.find_spec he).2,
        fun m hm hl hv => (Nat.find_min he hl) ⟨hm,hv⟩⟩⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose f hf using hs
  have hgood := J.eventually_mono hh hf
  have hne (m : ℕ) : J.Eventually fun j => f j ≠ m := by
    by_cases hm : b ≤ m
    · refine J.eventually_mono (J.eventually_and hgood (hc m hm)) ?_
      exact fun j hj he => hj.2 (he ▸ hj.1.2.1)
    exact J.eventually_mono hgood fun _ hj he => hm (he ▸ hj.1)
  refine ⟨f,?_,J.eventually_mono hgood fun _ hj => hj.2⟩
  intro n
  induction n with
  | zero => exact J.eventually_mono (hne 0) fun _ hj => Nat.pos_of_ne_zero hj
  | succ n ih =>
    exact J.eventually_mono (J.eventually_and ih (hne (n+1)))
      fun _ hj => lt_of_le_of_ne hj.1 hj.2.symm

end FloorFibre

section FloorMatrix

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

/-- Every label in the first block occurs as a distinguished coordinate.
No relation to an older smooth system is assumed. -/
structure FloorMatrix (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (d : ℕ → A) : Prop where
  singular : χ.IsSingular
  vertical : pseudopower (omegaStep χ) = Order.succ (omegaStep χ)
  regular : ∀ x, (u₀ x).IsRegular
  prog : ∀ x, #A < u₀ x
  system : JechSystem u₀ B
  mark : ∀ n, u₀ (d n) = finStep χ (n+1)

/-- The classification is for proper laws, not just ultrafilters.
A height oscillating between two fixed values need not give a
true cofinality. -/
def FloorReading (χ : Cardinal.{u}) (K : Ideal I) (r : I → ℕ)
    (τ : Cardinal.{u}) : Prop :=
  (∃ n, K.Eventually (fun x => r x = n) ∧ τ = finStep χ (n+1)) ∨
  (HeightDiverges K r ∧ τ = Order.succ (omegaStep χ))

def FloorPass (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (n : ℕ) (y : A) : Prop :=
  y ∈ B (finStep χ (n+1)) ∧ ∀ q < n, y ∉ B (finStep χ (q+1))

structure FloorVisit (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (K : Ideal I) (r : I → ℕ) (p : I → A) : Prop where
  proper : K.IsProper
  small : ∀ y, #I < u₀ y
  large : ∀ ρ < χ, K.Eventually fun x => ρ < u₀ (p x)
  pass : K.Eventually fun x => FloorPass χ B (r x) (p x)

end FloorMatrix

section FloorVisit

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.reject_low (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hn : ν < χ) :
    K.Eventually fun x => p x ∉ B ν :=
  K.eventually_mono (v.large _ hn) fun _ h hz =>
    h.not_ge ((w.system.generates _).le w.regular hz)

theorem FloorVisit.enters_terminal (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hh : HeightDiverges K r) :
    K.Eventually fun x => p x ∈ B (Order.succ (omegaStep χ)) := by
  obtain ⟨ρ,hρ,h⟩ := (w.system.generates _).tail_of_minimal_pp
    (omegaStep_singular w.singular.aleph0_le) w.regular w.prog w.vertical
  obtain ⟨n,hn⟩ := below_omegaStep hρ
  refine K.eventually_mono (K.eventually_and v.pass (hh n)) ?_
  intro x hx
  have hm : d (r x) ∈ B (Order.succ (omegaStep χ)) := by
    apply h
    · rw [w.mark]
      exact hn.trans_le ((finStep_strictMono _).monotone (by omega))
    rw [w.mark]
    exact finStep_lt_omegaStep _ _
  apply w.system.transitive _ _ hm
  rw [w.mark]
  exact hx.1.1

end FloorVisit

section FloorRange

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.reject_below (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hν : ν < Order.succ (omegaStep χ))
    (he : ∀ q, ν = finStep χ (q+1) → K.Eventually fun x => q < r x) :
    K.Eventually fun x => p x ∉ B ν := by
  by_cases hx : Possible u₀ ν
  · have hr := hx.1
    have hl := (Order.lt_succ_iff.mp hν).lt_of_ne
      (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
    rcases lt_trichotomy ν χ with hv|hv|hv
    · exact v.reject_low w hv
    · exact (w.singular.not_isRegular (hv ▸ hr)).elim
    obtain ⟨l,hl⟩ := below_omegaStep hl
    obtain ⟨q,hq⟩ := mem_finStep_interval hv hl.le
    apply K.eventually_mono (K.eventually_and v.pass (he q.val hq))
    intro x h
    rw [hq]
    exact h.1.2 q.val h.2
  rw [w.system.empty _ hx]
  exact K.eventually_of_forall fun _ h => h

theorem FloorVisit.min_floor (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (ht : HasTrueCofinality (frame (u₀ ∘ p) K) (length τ))
    (n : ℕ) (hn : ∀ q < n, finStep χ (q+1) < τ) :
    K.Eventually fun x => n ≤ r x := by
  have hw := (w.system.readout_iff w.regular w.prog v.small v.proper p).mp ht
  induction n with
  | zero => exact K.eventually_of_forall fun _ => Nat.zero_le _
  | succ m ih =>
    have hl := hw.2 _ (hn m (Nat.lt_succ_self _))
    have hi := ih (fun q h => hn q (Nat.lt_succ_of_lt h))
    apply K.eventually_mono (K.eventually_and hi (K.eventually_and hl v.pass))
    rintro x ⟨hx,hy,hz⟩
    exact Nat.succ_le_of_lt (hx.lt_of_ne fun he => hy (he.symm ▸ hz.1))

end FloorRange

section FloorActual

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.actual_fixed (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (he : K.Eventually fun x => r x = n) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length (finStep χ (n+1))) := by
  apply (w.system.readout_iff w.regular w.prog v.small v.proper p).mpr
  refine ⟨K.eventually_mono (K.eventually_and he v.pass) (fun _ h => h.1 ▸ h.2.1), ?_⟩
  intro ν hν
  refine v.reject_below w ((hν.trans (finStep_lt_omegaStep _ _)).trans
    (Order.lt_succ _)) ?_
  rintro q rfl
  have hq := Nat.lt_of_succ_lt_succ ((finStep_strictMono χ).lt_iff_lt.mp hν)
  exact K.eventually_mono he fun _ hx => hq.trans_eq hx.symm

theorem FloorVisit.actual_divergent (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) (hg : HeightDiverges K r) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length (Order.succ (omegaStep χ))) := by
  exact (w.system.readout_iff w.regular w.prog v.small v.proper p).mpr
    ⟨v.enters_terminal w hg, fun _ hν => v.reject_below w hν (fun q _ => hg q)⟩

end FloorActual

section FloorCharacter

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.read_iff (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length τ) ↔ FloorReading χ K r τ := by
  constructor
  · intro ht
    by_cases hτ : τ < Order.succ (omegaStep χ)
    · have hr := true_length_regular (fun x => w.regular (p x)) v.proper ht
      have hl := (Order.lt_succ_iff.mp hτ).lt_of_ne
        (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
      have hw := (w.system.readout_iff w.regular w.prog v.small v.proper p).mp ht
      have hχ : χ < τ := by
        rcases lt_trichotomy τ χ with h|h|h
        · exact (v.proper.not_eventually_of_forall_not (fun _ z => z.2 z.1)
            (K.eventually_and hw.1 (v.reject_low w h))).elim
        · exact (w.singular.not_isRegular (h ▸ hr)).elim
        exact h
      obtain ⟨l,hl⟩ := below_omegaStep hl
      obtain ⟨n,hn⟩ := mem_finStep_interval hχ hl.le
      left
      refine ⟨n.val,?_,hn⟩
      have hb := v.min_floor w ht n.val fun q hq =>
        (finStep_strictMono χ (Nat.succ_lt_succ hq)).trans_eq hn.symm
      apply K.eventually_mono (K.eventually_and hb (K.eventually_and v.pass hw.1))
      rintro x ⟨hx,hy,hz⟩
      exact (hx.eq_or_lt.resolve_right fun h => hy.2 n.val h (hn ▸ hz)).symm
    have hg : HeightDiverges K r := fun n =>
      v.min_floor w ht (n+1) fun q _ =>
        ((finStep_lt_omegaStep _ _).trans (Order.lt_succ _)).trans_le (not_lt.mp hτ)
    exact Or.inr ⟨hg,unique_tcf _ ht (v.actual_divergent w hg)⟩
  rintro (⟨n,he,rfl⟩ | ⟨hg,rfl⟩)
  · exact v.actual_fixed w he
  exact v.actual_divergent w hg

end FloorCharacter

section ClubTrueLift

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubReading.sum (h : ClubReading k) (hb : ClubReading b)
    (hu : U.IsUltrafilterDual) {Y : Point δ → Ideal (Point δ)}
    (hy : ∀ i, (Y i).IsUltrafilterDual)
    (he : U.Eventually fun i => HasTrueCofinality (frame k (Y i)) (length (b i)))
    (ht : HasTrueCofinality (frame b U) (length τ)) :
    HasTrueCofinality (frame k (U.fubini Y)) (length τ) := by
  choose z hz h' using fun i => h.realize (hy i)
  have hh : U.Eventually fun i => b i = z i :=
    U.eventually_mono he fun i hi => unique_tcf _ hi (h' i)
  exact fubini_tcf h.regular h.prog Y hy h' hu
    (tcf_of_eventual_eq hb.regular hz hu.1 (true_length_regular hb.regular hu.1 ht) hh ht)

end ClubTrueLift

section InnerUpperTransfer

variable {I X Z : Type u} {a : I → Cardinal.{u}} {b : Z → Cardinal.{u}}
  {W : X → Ideal I} {K P : Ideal X} {U : Ideal I} {L : Ideal Z} {π : X → Z}
  {τ σ : Cardinal.{u}}

theorem inner_le_sum_reading (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hu : ∀ x, (W x).IsUltrafilterDual) (hK : K.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a (K.fubini W)) (length τ)) :
    K.Eventually fun x => ∀ ν : Cardinal.{u}, HasTrueCofinality (frame a (W x)) (length ν) →
      ν ≤ τ := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hh : (K.fubini W).Eventually (· ∈ (B τ)) :=
    ((hK.fubini W hu).small_or_compl_small _).resolve_left
      (ultra_generator hr hp (hB.generates _) (hK.fubini W hu) ht)
  exact K.eventually_mono ((Ideal.fubini_eventually_iff K W _).mp hh)
    fun x hx _ h => hB.tcf_le_of_mem (hu x) h hx

end InnerUpperTransfer

end InfinitaryCombinatorics.PCF
