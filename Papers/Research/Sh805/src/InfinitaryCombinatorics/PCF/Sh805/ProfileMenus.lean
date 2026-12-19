import InfinitaryCombinatorics.PCF.Sh805.CutProfiles
import InfinitaryCombinatorics.PCF.Sh805.RowFloors

/-!
# Supports of menus of low profiles

Classify all values above the floor using a common family of generators
on both sorts of coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section MenuCover

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

def MenuHats (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (N : ℕ) : Set A :=
  {x | x ∈ B (Order.succ (omegaStep χ)) ∨ ∃ q < N, x ∈ B (finStep χ (q+1))}

def CoversFloor (χ : Cardinal.{u}) (B : Cardinal.{u} → Set A) (N : ℕ) : Prop :=
  ∀ n, B (finStep χ (n+1)) ⊆ MenuHats χ B N

theorem FloorMatrix.cover (w : FloorMatrix χ u₀ B d) : ∃ N, CoversFloor χ B N := by
  obtain ⟨ρ,hρ,h⟩ := (w.system.generates _).tail_of_minimal_pp
    (omegaStep_singular w.singular.aleph0_le) w.regular w.prog w.vertical
  obtain ⟨N,hN⟩ := below_omegaStep hρ
  refine ⟨N,fun n x hx => ?_⟩
  by_cases hlt : n < N
  · exact Or.inr ⟨n,hlt,hx⟩
  have hm : d n ∈ B (Order.succ (omegaStep χ)) := by
    apply h
    · rw [w.mark]
      exact hN.trans_le ((finStep_strictMono _).monotone (by omega))
    rw [w.mark]
    exact finStep_lt_omegaStep _ _
  left
  apply w.system.transitive _ _ hm
  rw [w.mark]
  exact hx

theorem FloorMatrix.prior (w : FloorMatrix χ u₀ B d)
    (hp : U.IsProper) (ht : HasTrueCofinality (frame u₀ U) (length τ))
    (n : ℕ) (hn : ∀ q < n, finStep χ (q+1) < τ) :
    U.Eventually fun x => ∀ q < n, x ∉ B (finStep χ (q+1)) := by
  have hw := (w.system.readout_iff w.regular w.prog w.prog hp id).mp ht
  induction n with
  | zero => exact U.eventually_of_forall fun _ q hq => (Nat.not_lt_zero q hq).elim
  | succ m ih =>
    have hl := hw.2 _ (hn m (Nat.lt_succ_self _))
    apply U.eventually_mono (U.eventually_and (ih (fun q hq => hn q (by omega))) hl)
    rintro x h q hq
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h'|rfl
    · exact h.1 q h'
    exact h.2

theorem FloorMatrix.cover_away (w : FloorMatrix χ u₀ B d)
    (hp : U.IsProper) (ht : HasTrueCofinality (frame u₀ U) (length τ))
    (hτ : Order.succ (omegaStep χ) < τ) (N : ℕ) :
    U.Eventually fun x => x ∉ MenuHats χ B N := by
  have hw := (w.system.readout_iff w.regular w.prog w.prog hp id).mp ht
  have h := w.prior hp ht N fun _ _ =>
    (finStep_lt_omegaStep _ _).trans ((Order.lt_succ _).trans hτ)
  apply U.eventually_mono (U.eventually_and (hw.2 _ hτ) h)
  rintro x hx (hs|⟨n,hn,hh⟩)
  · exact hx.1 hs
  exact hx.2 n hn hh

theorem FloorMatrix.cover_bound (w : FloorMatrix χ u₀ B d)
    (hP : P ⊆ MenuHats χ B N) (ht : OnSupport u₀ P τ) :
    τ ≤ Order.succ (omegaStep χ) := by
  obtain ⟨U,hu,hh,ht⟩ := ht
  have hp : U.Eventually (· ∈ P) := Classical.byContradiction fun h =>
    hh ((hu.small_iff_not_eventually _).mpr h)
  by_contra! h
  exact hu.1.not_eventually_of_forall_not (fun x hx => hx.2 (hP hx.1))
    (U.eventually_and hp (w.cover_away hu.1 ht h N))

theorem FloorMatrix.first_case (w : FloorMatrix χ u₀ B d)
    (ht : OnSupport u₀ P τ) (hl : χ < τ) (hh : τ < Order.succ (omegaStep χ)) :
    ∃ n, τ = finStep χ (n+1) := by
  obtain ⟨U,hu,_,he⟩ := ht
  have hr := true_length_regular w.regular hu.1 he
  have hv := (Order.lt_succ_iff.mp hh).lt_of_ne
    (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
  obtain ⟨m,hm⟩ := below_omegaStep hv
  obtain ⟨n,hn⟩ := mem_finStep_interval hl hm.le
  exact ⟨n.val,hn⟩

def menuSupport (M : ℕ → Set A) (S : Set ℕ) : Set A := ⋃ m ∈ S, M m

structure FloorMenu (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (r : ℕ → ℕ) (M : ℕ → Set A) : Prop where
  signed : ∀ m, ∀ x ∈ M m, FloorPass χ B (r m) x
  hit : ∀ m, OnSupport u₀ (M m) (finStep χ (r m+1))

theorem FloorMenu.sub (v : FloorMenu χ u₀ B r M) (hn : CoversFloor χ B N) :
    menuSupport M S ⊆ MenuHats χ B N := by
  intro x hx
  obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp hx
  exact hn _ (v.signed m x hm).1

theorem FloorMenu.identify (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d)
    (ht : OnSupport u₀ (menuSupport M S) (finStep χ (n+1))) :
    ∃ m ∈ S, r m = n := by
  obtain ⟨U,hu,hh,ht⟩ := ht
  have hp : U.Eventually (· ∈ menuSupport M S) :=
    Classical.byContradiction fun h => hh ((hu.small_iff_not_eventually _).mpr h)
  have hw := (w.system.readout_iff w.regular w.prog w.prog hu.1 id).mp ht
  have he := w.prior hu.1 ht n fun _ hq => finStep_strictMono _ (Nat.succ_lt_succ hq)
  by_contra h
  apply hu.1.not_eventually_of_forall_not _
    (U.eventually_and hp (U.eventually_and hw.1 he))
  rintro x ⟨hx,h₁,h₂⟩
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp hx
  have hs := v.signed m x hx'
  rcases lt_trichotomy (r m) n with hl|hl|hl
  · exact h₂ _ hl hs.1
  · exact h ⟨m,hm,hl⟩
  exact hs.2 n hl h₁

theorem FloorMenu.max_iff (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d) :
    OnSupport u₀ (menuSupport M S) (Order.succ (omegaStep χ)) ↔
      ∀ n, ∃ m ∈ S, n < r m := by
  constructor
  · rintro ⟨U,hu,hh,ht⟩ n
    have hp : U.Eventually (· ∈ menuSupport M S) :=
      Classical.byContradiction fun h => hh ((hu.small_iff_not_eventually _).mpr h)
    have he := w.prior hu.1 ht (n+1)
      fun _ _ => (finStep_lt_omegaStep _ _).trans (Order.lt_succ _)
    by_contra h
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and hp he)
    rintro x ⟨hx,hx'⟩
    obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp hx
    have hl : r m ≤ n := le_of_not_gt fun hn => h ⟨m,hm,hn⟩
    exact hx' _ (Nat.lt_succ_of_le hl) (v.signed m x hm').1
  intro hb
  have hm (m : ℕ) (h : m ∈ S) : OnSupport u₀ (menuSupport M S) (finStep χ (r m+1)) :=
    (v.hit m).mono fun _ hx => mem_iUnion₂.mpr ⟨m,h,hx⟩
  obtain ⟨m,h,_⟩ := hb 0
  have hn : (menuSupport M S).Nonempty := by
    obtain ⟨U,_,hu,_⟩ := hm m h
    by_contra! he
    apply hu
    rw [he]
    exact U.empty_small
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum w.regular w.prog hn
  obtain ⟨N,hN⟩ := w.cover
  have ha := w.cover_bound (v.sub hN) hτ
  have he : Order.succ (omegaStep χ) ≤ τ := by
    by_contra! ht
    obtain ⟨n,hq⟩ := w.first_case hτ ((lt_finStep_succ _ _).trans_le (hmax _ (hm m h))) ht
    obtain ⟨s,hs,hr⟩ := hb n
    exact (finStep_strictMono χ (Nat.succ_lt_succ hr)).not_ge ((hmax _ (hm s hs)).trans_eq hq)
  exact ha.antisymm he ▸ hτ

theorem FloorMenu.spectrum (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d) (S : Set ℕ) (hχ : χ < τ) :
    OnSupport u₀ (menuSupport M S) τ ↔
      (∃ m ∈ S, τ = finStep χ (r m+1)) ∨
      (τ = Order.succ (omegaStep χ) ∧ ∀ n, ∃ m ∈ S, n < r m) := by
  constructor
  · intro ht
    obtain ⟨N,hN⟩ := w.cover
    rcases (w.cover_bound (v.sub hN) ht).eq_or_lt with he|he
    · exact Or.inr ⟨he,(v.max_iff w).mp (he ▸ ht)⟩
    obtain ⟨n,rfl⟩ := w.first_case ht hχ he
    obtain ⟨m,hm,hn⟩ := v.identify w ht
    exact Or.inl ⟨m,hm,by rw [hn]⟩
  rintro (⟨m,hm,rfl⟩|⟨rfl,hs⟩)
  · exact (v.hit m).mono fun _ hx => mem_iUnion₂.mpr ⟨m,hm,hx⟩
  exact (v.max_iff w).mpr hs

theorem FloorMatrix.gap (w : FloorMatrix χ u₀ B d)
    (hN : CoversFloor χ B N) (hq : ∀ y ∈ Q, y ∉ MenuHats χ B N)
    (hχ : χ < τ) (hτ : τ ≤ Order.succ (omegaStep χ)) :
    ¬OnSupport u₀ Q τ := by
  intro ht
  have hs : B τ ⊆ MenuHats χ B N := by
    rcases hτ.eq_or_lt with rfl|he
    · exact fun _ h => Or.inl h
    obtain ⟨n,rfl⟩ := w.first_case ht hχ he
    exact hN n
  obtain ⟨U,hu,hq',ht⟩ := ht
  have hp : U.Eventually (· ∈ Q) := Classical.byContradiction fun h =>
    hq' ((hu.small_iff_not_eventually _).mpr h)
  have he := (w.system.readout_iff w.regular w.prog w.prog hu.1 id).mp ht
  exact hu.1.not_eventually_of_forall_not (fun _ h => hq _ h.1 (hs h.2))
    (U.eventually_and hp he.1)

end MenuCover

section MenuCarrier

variable {δ μ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C : Set (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)} {i : Point δ}

noncomputable def menuData (k : Point δ → Cardinal.{u}) (g : ℕ → Point δ → Ordinal.{u}) :
    (Point δ × ℕ) ⊕ (Point δ × ℕ) → Cardinal.{u} :=
  Sum.elim (fun x => max (Order.succ δ) (endpointCofs (g x.2) x.1)) (rowArray k)

def menuLow (m : ℕ) (l : Point δ) : (Point δ × ℕ) ⊕ (Point δ × ℕ) :=
  Sum.inl (l,m)

def menuRaw (m : ℕ) (l : Point δ) : (Point δ × ℕ) ⊕ (Point δ × ℕ) :=
  Sum.inr (l,m)

theorem CutRowData.menu_regular (p : CutRowData k μ G C) (g : ℕ → Point δ → Ordinal.{u})
    (y) : (menuData k g y).IsRegular ∧ δ < menuData k g y := by
  rcases y with ⟨l,m⟩ | ⟨l,m⟩
  · change (max (Order.succ δ) (endpointCofs (g m) l)).IsRegular ∧
      δ < max (Order.succ δ) (endpointCofs (g m) l)
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (endpointCofs (g m) l) with hh|hh
    · rw [max_eq_right hh]
      exact endpointCofs_regular _ _
    rw [max_eq_left hh]
    exact isRegular_succ p.uncountable.le
  refine ⟨rowArray_regular p.aleph (l,m),?_⟩
  change δ < horizontalRow k m l
  cases m with
  | zero => exact (p.large _).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  | succ n => exact (p.large _).trans (lt_finStep_succ _ _)

structure MenuAtlas (k : Point δ → Cardinal.{u}) (i : Point δ)
    (g : ℕ → Point δ → Ordinal.{u})
    (F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))) : Prop where
  matrix : FloorMatrix (k i) (menuData k g) F (fun m => menuRaw (m+1) i)
  size : ∀ y, #(Point δ) < menuData k g y

theorem CutRowData.menu_atlas (p : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (g : ℕ → Point δ → Ordinal.{u}) : ∃ F, MenuAtlas k i g F := by
  have hh : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hh]
    exact (mul_le_mul' le_rfl p.uncountable.le).trans_eq (mul_eq_self p.uncountable.le)
  have he : #((Point δ × ℕ) ⊕ (Point δ × ℕ)) ≤ δ := by
    simp only [mk_sum,lift_id]
    exact (add_le_add hp hp).trans_eq (add_eq_self p.uncountable.le)
  have hg (y) := he.trans_lt (p.menu_regular g y).2
  obtain ⟨F,hF⟩ := jech_9_5 (fun y => (p.menu_regular g y).1) hg
  have hs := p.continuous.singular p.strict hi p.uncountable (p.large i)
  exact ⟨F,⟨hs,p.vertical i,fun y => (p.menu_regular g y).1,hg,hF,fun _ => rfl⟩,
    fun y => hh.trans_lt (p.menu_regular g y).2⟩

end MenuCarrier

end InfinitaryCombinatorics.PCF
