/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
Modified for Lean 4.30 and arbitrary universes. Use the sharp finite
power-set tower, taking a successor only after the iteration.
-/
import InfinitaryCombinatorics.Bridges.Palomar.EndHomogeneous

namespace InfinitaryCombinatorics
open Palomar.Tools Palomar.EndHomogeneous
universe u

/-- The finite beth hierarchy starting at the colour bound. -/
noncomputable def bethTower (κ : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => κ
  | n + 1 => 2 ^ bethTower κ n

theorem le_bethTower (κ : Cardinal.{u}) : ∀ n, κ ≤ bethTower κ n
  | 0 => le_rfl
  | n + 1 => (le_bethTower κ n).trans (Cardinal.cantor _).le

namespace Palomar
noncomputable def finiteERBound (κ : Cardinal.{u}) (n : ℕ) :=
  Order.succ (bethTower κ (n - 1))

/-- Homogeneity up to arity `N`: the exact statement the finite-arity induction will prove.
Any well-ordered source of size `≥ finiteERBound κ N` and any `ℕ`-indexed family of colorings
with color types of size `≤ κ` have a single `κ⁺`-suborder homogeneous for **all** arities
`≤ N` simultaneously. The family is `ℕ`-indexed from the start, per the design note that the
all-arity theorem must recurse internally over arity, not iterate over the external
sequence. -/
def FiniteArityHomogeneousUpTo (κ : Cardinal.{u}) (N : ℕ) : Prop :=
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I],
    Cardinal.mk I ≥ finiteERBound κ N →
    ∀ (C : ℕ → Type u) (_ : ∀ n, Cardinal.mk (C n) ≤ κ) (c : ∀ n, (Fin n ↪o I) → C n),
    ∃ e : (Order.succ κ).ord.ToType ↪o I,
      ∀ n, n ≤ N → ∀ t t' : Fin n ↪o I,
        (∀ k, t k ∈ Set.range e) → (∀ k, t' k ∈ Set.range e) →
        c n t = c n t'

theorem exists_gt_succOrdToType {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (x : (Order.succ κ).ord.ToType) : ∃ y : (Order.succ κ).ord.ToType, x < y := by
  set d : Set.Iio (Order.succ κ).ord := Ordinal.ToType.mk.symm x
  have hδ : d.1 < (Order.succ κ).ord := d.2
  have hsucc : Order.succ d.1 < (Order.succ κ).ord := succ_lt_ord_of_lt hκ hδ
  refine ⟨Ordinal.ToType.mk ⟨Order.succ d.1, hsucc⟩, ?_⟩
  have hx : x = Ordinal.ToType.mk d := (Ordinal.ToType.mk.apply_symm_apply x).symm
  rw [hx]
  exact Ordinal.ToType.mk.lt_iff_lt.mpr
    (show d < ⟨Order.succ d.1, hsucc⟩ from Order.lt_succ d.1)

section Factoring

/-- Factor a finite tuple through an order embedding: a tuple whose values lie in the range
of `f : J ↪o I` is the `f`-image of a (unique) tuple in `J`. The order structure transports
back through `f.lt_iff_lt`, so the preimage tuple is again an order embedding. -/
theorem exists_orderEmbedding_factor {J I : Type*} [LinearOrder J] [LinearOrder I]
    {m : ℕ} (f : J ↪o I) (t : Fin m ↪o I) (ht : ∀ k, t k ∈ Set.range f) :
    ∃ s : Fin m ↪o J, s.trans f = t := by
  choose g hg using ht
  have hmono : StrictMono g := fun a b hab =>
    f.lt_iff_lt.mp (by rw [hg a, hg b]; exact t.strictMono hab)
  exact ⟨OrderEmbedding.ofStrictMono g hmono, DFunLike.ext _ _ hg⟩

/-- Every `(n+2)`-tuple is its `castSucc`-prefix extended by its last point — the
decomposition through which end-homogeneity reaches an arbitrary top-arity tuple. -/
theorem eq_appendLastOE {I : Type*} [LinearOrder I] {n : ℕ} (t : Fin (n + 2) ↪o I) :
    t = appendLastOE (Fin.castSuccOrderEmb.trans t) (t (Fin.last (n + 1)))
      (fun k => t.strictMono (Fin.castSucc_lt_last k)) := by
  refine DFunLike.ext _ _ fun k => ?_
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [appendLastOE_last (Fin.castSuccOrderEmb.trans t) (t (Fin.last (n + 1)))
      (fun k => t.strictMono (Fin.castSucc_lt_last k))]
  · rw [appendLastOE_castSucc (Fin.castSuccOrderEmb.trans t) (t (Fin.last (n + 1)))
      (fun k => t.strictMono (Fin.castSucc_lt_last k))]
    rfl

end Factoring
theorem finiteArityHomogeneousUpTo_zero (κ : Cardinal.{u}) (_hκ : Cardinal.aleph0 ≤ κ) :
    FiniteArityHomogeneousUpTo κ 0 := by
  intro I _ _ hI C hC c
  have hI' : Order.succ κ ≤ Cardinal.mk I := hI
  obtain ⟨e⟩ := exists_ordToType_embedding_of_card_ge hI'
  refine ⟨e, ?_⟩
  intro n hn t t' ht ht'
  match n, hn with
  | 0, _ => exact congrArg (c 0) (by ext k; exact Fin.elim0 k)
  | (m + 1), h => exact absurd h (by omega)

/-- **Arity `≤ 1`.** Homogeneity up to arity `1` from a `κ⁺`-sized source: point pigeonhole
(`exists_large_fiber_of_small_codomain`) on the point coloring `x ↦ c 1 (oneTupleOE x)`
yields a `κ⁺`-sized monochromatic fiber, which re-well-orders into a `κ⁺`-suborder. -/
theorem finiteArityHomogeneousUpTo_one (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    FiniteArityHomogeneousUpTo κ 1 := by
  intro I _ _ hI C hC c
  have hI' : Order.succ κ ≤ Cardinal.mk I := hI
  obtain ⟨b, hb⟩ := exists_large_fiber_of_small_codomain hκ hI' (hC 1)
    (fun x => c 1 (oneTupleOE x))
  obtain ⟨e₀⟩ := exists_ordToType_embedding_of_card_ge hb
  refine ⟨e₀.trans (OrderEmbedding.subtype _), ?_⟩
  have key : ∀ t : Fin 1 ↪o I,
      (∀ k, t k ∈ Set.range (e₀.trans (OrderEmbedding.subtype _))) → c 1 t = b := by
    intro t ht
    obtain ⟨m, hm⟩ := ht 0
    have hmem : c 1 (oneTupleOE (t 0)) = b := by
      rw [← hm]
      exact (e₀ m).2
    rw [orderEmbedding_fin_one_eq' t]
    exact hmem
  intro n hn t t' ht ht'
  match n, hn with
  | 0, _ => exact congrArg (c 0) (by ext k; exact Fin.elim0 k)
  | 1, _ => rw [key t ht, key t' ht']
  | (m + 2), h => exact absurd h (by omega)

theorem finiteArityHomogeneousUpTo_step (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (n : ℕ)
    (ih : FiniteArityHomogeneousUpTo κ (n + 1)) : FiniteArityHomogeneousUpTo κ (n + 2) := by
  intro I _ _ hI C hC c
  let lam := bethTower κ n
  have hκlam : κ ≤ lam := le_bethTower κ n
  have hlam : Cardinal.aleph0 ≤ lam := hκ.trans hκlam
  have hI' : Order.succ ((2 : Cardinal.{u}) ^ lam) ≤ Cardinal.mk I := hI
  -- End-homogenize the top-arity coloring.
  obtain ⟨f, hf⟩ := exists_endHomogeneous_of_large lam hlam ((hC (n + 2)).trans hκlam) n hI'
    (c (n + 2))
  -- The no-max choice on the engine's output order.
  choose nxt hnxt using exists_gt_succOrdToType hlam
  have habove : ∀ (s : Fin (n + 1) ↪o (Order.succ lam).ord.ToType) (k : Fin (n + 1)),
      s k < nxt (s (Fin.last n)) :=
    fun s k => (s.monotone (Fin.le_last k)).trans_lt (hnxt _)
  -- The induced top-arity color of an `(n+1)`-tuple in the suborder.
  let ind : (Fin (n + 1) ↪o (Order.succ lam).ord.ToType) → C (n + 2) := fun s =>
    c (n + 2) (appendLastOE (s.trans f) (f (nxt (s (Fin.last n))))
      (fun k => f.strictMono (habove s k)))
  -- The second component of the pulled-back family: the induced color at arity `n+1`,
  -- `none` elsewhere.
  let extra : ∀ m, (Fin m ↪o (Order.succ lam).ord.ToType) → Option (C (n + 2)) :=
    Function.update (fun _ _ => none) (n + 1) (fun s => some (ind s))
  have hextra : extra (n + 1) = fun s => some (ind s) := Function.update_self _ _ _
  have hD : ∀ m, Cardinal.mk (C m × Option (C (n + 2))) ≤ κ := by
    intro m
    calc Cardinal.mk (C m × Option (C (n + 2)))
        = Cardinal.mk (C m) * (Cardinal.mk (C (n + 2)) + 1) := by
          simp [Cardinal.mk_option]
      _ ≤ κ * (κ + 1) := mul_le_mul' (hC m) (add_le_add (hC (n + 2)) le_rfl)
      _ = κ * κ := by rw [Cardinal.add_one_eq hκ]
      _ = κ := Cardinal.mul_eq_self hκ
  have hJ : Cardinal.mk ((Order.succ lam).ord.ToType) ≥ finiteERBound κ (n + 1) := by
    rw [Cardinal.mk_ord_toType]
    exact le_rfl
  -- Feed the pulled-back family (original colors + induced color) to the IH.
  obtain ⟨e, he⟩ := ih ((Order.succ lam).ord.ToType) hJ
    (fun m => C m × Option (C (n + 2))) hD
    (fun m s => (c m (s.trans f), extra m s))
  refine ⟨e.trans f, ?_⟩
  -- Factor a tuple from the final suborder through the composite embedding.
  have factor : ∀ {m : ℕ} (t : Fin m ↪o I), (∀ k, t k ∈ Set.range (e.trans f)) →
      ∃ s : Fin m ↪o (Order.succ lam).ord.ToType,
        (∀ k, s k ∈ Set.range e) ∧ s.trans f = t := by
    intro m t ht
    obtain ⟨w, hw⟩ := exists_orderEmbedding_factor (e.trans f) t ht
    exact ⟨w.trans e, fun k => ⟨w k, rfl⟩, hw⟩
  -- Every top-arity tuple from the suborder carries the induced color of its prefix.
  have key : ∀ (t : Fin (n + 2) ↪o I), (∀ k, t k ∈ Set.range (e.trans f)) →
      ∃ s : Fin (n + 1) ↪o (Order.succ lam).ord.ToType,
        (∀ k, s k ∈ Set.range e) ∧ c (n + 2) t = ind s := by
    intro t ht
    obtain ⟨s, hsr, hs⟩ := factor (Fin.castSuccOrderEmb.trans t) (fun k => ht k.castSucc)
    refine ⟨s, hsr, ?_⟩
    have hxlt : ∀ k : Fin (n + 1), (s.trans f) k < t (Fin.last (n + 1)) := fun k => by
      rw [DFunLike.congr_fun hs k]
      exact t.strictMono (Fin.castSucc_lt_last k)
    obtain ⟨u, hu⟩ := ht (Fin.last (n + 1))
    calc c (n + 2) t
        = c (n + 2) (appendLastOE (Fin.castSuccOrderEmb.trans t) (t (Fin.last (n + 1)))
            (fun k => t.strictMono (Fin.castSucc_lt_last k))) :=
          congrArg (c (n + 2)) (eq_appendLastOE t)
      _ = c (n + 2) (appendLastOE (s.trans f) (t (Fin.last (n + 1))) hxlt) :=
          congrArg (c (n + 2))
            (appendLastOE_congr (fun k => (DFunLike.congr_fun hs k).symm) rfl _ _)
      _ = c (n + 2) (appendLastOE (s.trans f) (f (nxt (s (Fin.last n))))
            (fun k => f.strictMono (habove s k))) :=
          hf (s.trans f) (t (Fin.last (n + 1))) (f (nxt (s (Fin.last n))))
            (fun k => ⟨s k, rfl⟩) ⟨e u, hu⟩ ⟨nxt (s (Fin.last n)), rfl⟩
            hxlt (fun k => f.strictMono (habove s k))
      _ = ind s := rfl
  -- The homogeneity conclusion, per arity.
  intro m hm t t' ht ht'
  obtain hlt | rfl := hm.lt_or_eq
  · -- Arities `≤ n+1`: the first component of the pulled-back family through the IH.
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp hlt
    obtain ⟨s, hsr, hs⟩ := factor t ht
    obtain ⟨s', hsr', hs'⟩ := factor t' ht'
    have h1 : c m (s.trans f) = c m (s'.trans f) :=
      congrArg Prod.fst (he m hm' s s' hsr hsr')
    rw [← hs, ← hs']
    exact h1
  · -- Arity `n+2`: end-homogeneity reduces to the induced color, constant by the IH.
    obtain ⟨s, hsr, hcs⟩ := key t ht
    obtain ⟨s', hsr', hcs'⟩ := key t' ht'
    have h2 : extra (n + 1) s = extra (n + 1) s' :=
      congrArg Prod.snd (he (n + 1) le_rfl s s' hsr hsr')
    have hxs : extra (n + 1) s = some (ind s) := congrFun hextra s
    have hxs' : extra (n + 1) s' = some (ind s') := congrFun hextra s'
    rw [hcs, hcs']
    exact Option.some_inj.mp ((hxs.symm.trans h2).trans hxs')

theorem finiteArityHomogeneousUpTo_all (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∀ N : ℕ, FiniteArityHomogeneousUpTo κ N
  | 0 => finiteArityHomogeneousUpTo_zero κ hκ
  | 1 => finiteArityHomogeneousUpTo_one κ hκ
  | (n + 2) =>
    finiteArityHomogeneousUpTo_step κ hκ n (finiteArityHomogeneousUpTo_all κ hκ (n + 1))

end Palomar
end InfinitaryCombinatorics
