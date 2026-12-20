import InfinitaryCombinatorics.InnerModel.Tables.ReadData

/-! # Finitely many cardinals in [𝔡,𝔠) means a finite successor gap -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open YesMetaZFC.SetTheory.Combinatorics Invariants PCF TBE.PsiSpace.Stars

private def step (n : ℕ) : Cardinal.{0} := Order.succ^[n] dominatingNumber

private theorem step_next (n : ℕ) : step (n+1) = Order.succ (step n) :=
  Function.iterate_succ_apply' ..

private theorem increasing : StrictMono step :=
  strictMono_nat_of_lt_succ fun n => by rw [step_next]; exact Order.lt_succ _

private theorem values (n : ℕ) {κ : Cardinal.{0}}
    (lo : dominatingNumber ≤ κ) (hi : κ < step n) : ∃ i : Fin n, κ = step i.val := by
  induction n with
  | zero => exact (hi.not_ge lo).elim
  | succ n ih =>
    rw [step_next, Order.lt_succ_iff] at hi
    rcases hi.eq_or_lt with e | lt
    · exact ⟨Fin.last n, e⟩
    obtain ⟨i, e⟩ := ih lt
    exact ⟨i.castSucc, e⟩

theorem gap_read :
    Gap (pairs zf) naturals (ordinals.val dominatingNumber.ord)
      (ordinals.val (𝔠 : Cardinal.{0}).ord) ↔
      ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber := by
  constructor
  · rintro ⟨B, intv, fin⟩
    by_contra miss
    have lt (n) : step n < 𝔠 := by
      refine lt_of_le_of_ne ?_ (fun e => miss ⟨n, e.symm⟩)
      induction n with
      | zero => exact dominating_le_continuum
      | succ n ih =>
        rw [step_next]
        exact Order.succ_le_iff.mpr (ih.lt_of_ne (fun e => miss ⟨n, e.symm⟩))
    obtain ⟨X, ⟨p⟩⟩ := Products.present B
    have existsIndex n : ∃ x, ordinals.val (step n).ord = p.code x :=
      (p.mem _).mp ((intv _).mpr ⟨ordinals.into (ord_lt_ord.mpr (lt n)), ordinals.cardinal _,
        ordinals.le.mpr (ord_le_ord.mpr (increasing.monotone (Nat.zero_le n)))⟩)
    choose f hf using existsIndex
    have inj : Function.Injective f := by
      intro m n e
      exact increasing.injective (ord_injective (ordinals.injective
        ((hf m).trans ((congrArg p.code e).trans (hf n).symm))))
    have ltX := Cardinal.lt_aleph0_iff_finite.mpr ((finite_iff p).mp fin)
    exact ltX.not_ge ((aleph0_le_mk ℕ).trans (mk_le_of_injective inj))
  rintro ⟨n, e⟩
  change (𝔠 : Cardinal.{0}) = step n at e
  rw [e]
  let f : Fin n → V.{0}.Domain := fun i => ordinals.val (step i.val).ord
  have inj : Function.Injective f := fun _ _ eq =>
    Fin.ext (increasing.injective (ord_injective (ordinals.injective eq)))
  let p : Presents (Fin n) (collect f) := ⟨f, inj, mem_collect f⟩
  refine ⟨collect f, ?_, (finite_iff p).mpr (by infer_instance)⟩
  intro r
  constructor
  · intro m
    obtain ⟨i, rfl⟩ := (p.mem r).mp m
    exact ⟨ordinals.into (ord_lt_ord.mpr (increasing i.isLt)), ordinals.cardinal _,
      ordinals.le.mpr (ord_le_ord.mpr (increasing.monotone (Nat.zero_le i.val)))⟩
  rintro ⟨lt, ck, le⟩
  obtain ⟨κ, rfl⟩ := initial ck
  obtain ⟨i, rfl⟩ := values n (ord_le_ord.mp (ordinals.le.mp le)) (ord_lt_ord.mp (ordinals.lt.mp lt))
  exact p.point i

theorem gap_native_iff :
    V.{0}.SatisfiesSentence finiteGap ↔ ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber := by
  rw [gap_iff_models zf, ← gap_read]
  constructor
  · intro h
    obtain ⟨N, P, data⟩ := data_exists
    exact h _ N P _ _ data
  intro h w N P d c data
  obtain ⟨rfl, rfl, rfl⟩ := normalize data
  exact h

end InfinitaryCombinatorics.DoddJensen.Tables
