import Formalizations.CHBracket.Represent
import InfinitaryCombinatorics.Forcing.Preservation

/-!
# Chain condition and size of the Boolean algebra

For every sequence of conditions one term is compatible with
measure-many others. Rebase its ultrapower representative over that
term. The new representative supplies actual common extensions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

abbrev P (κ : Cardinal.{0}) [OrderBot (Stage κ)] := Iter (Stage κ)
abbrev B (κ : Cardinal.{0}) [OrderBot (Stage κ)] := Completion (P κ)

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

include M

theorem many_compatible (f : Stage κ → P κ) : ∃ i, ∀ᶠ j in M.U, Compatible (f i) (f j) := by
  obtain ⟨r,h⟩ := M.every f
  obtain ⟨i,hi⟩ := ((M.over_base r).and h).exists
  have l : f i ≤ r.base := hi.2.symm.le.trans hi.1
  have low : r.rebase l ≤ r := Family.rebase_le l
  refine ⟨i,(((M.over_base (r.rebase l)).and (M.order.mp low)).and h).mono ?_⟩
  exact fun j u => ⟨_,u.1.1,u.1.2.trans_eq u.2⟩

theorem chain : ChainCondition κ (B κ) := by
  intro A pos anti
  by_contra! big
  obtain ⟨g⟩ := ((mk_ord_toType κ).le.trans big : #(Stage κ) ≤ #A)
  have choose (i) : ∃ p : P κ, cone p ≤ (g i).val := by
    obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ (pos _ (g i).property)
    exact ⟨_,l⟩
  choose f hf using choose
  obtain ⟨i,h⟩ := M.many_compatible f
  obtain ⟨j,comp,ne⟩ := (h.and (M.free i)).exists
  exact cone_compat.mpr comp (bot_unique ((inf_le_inf (hf i) (hf j)).trans_eq
    (anti (g i).property (g j).property (fun e => ne (g.injective (Subtype.ext e.symm))))))

omit [OrderBot (Stage κ)] in
theorem sigma_size {X : Stage κ → Type} (small : ∀ i, #(X i) < κ) :
    #(Σ i, X i) ≤ κ := by
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  rw [mk_ord_toType]
  exact (mul_le_mul_right (ciSup_le' fun i => (small i).le) _).trans_eq (mul_eq_self M.unc.le)

omit [OrderBot (Stage κ)] in
theorem function_size {Y T : Type} (s : #Y < κ) (t : #T ≤ κ) : #(Y → T) ≤ κ := by
  obtain ⟨e⟩ := t.trans_eq (mk_ord_toType κ).symm
  let f (g : Y → T) (y : Y) := e (g y)
  have bounded (g : Y → T) : ∃ i : Stage κ, ∀ y, f g y < i :=
    (M.meet s (P := fun y i => f g y < i) (fun _ => M.high _)).exists
  let enc (g : Y → T) : Σ i : Stage κ, (Y → Iio i) :=
    ⟨(bounded g).choose,fun y => ⟨f g y,(bounded g).choose_spec y⟩⟩
  have inj : Function.Injective enc := by
    intro g h eq
    apply funext
    intro y
    exact e.injective (congrArg (fun u : Σ i : Stage κ, (Y → Iio i) => (u.2 y).val) eq)
  exact (mk_le_of_injective inj).trans (M.sigma_size fun i => M.power_small s (initial i))

theorem iteration_size : #(P κ) ≤ κ := by
  let code (p : P κ) := (listOf p,describe p (listOf p))
  have inj : Function.Injective code := by
    intro p q eq
    obtain ⟨l,d⟩ := Prod.mk.inj eq
    have n : Moves p q (range (listOf p)) id :=
      same_description (recorded p) (recorded q) d (congrFun l)
    exact (same_description (e := id) (recorded p) (recorded p) rfl (fun _ => rfl)).unique n
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_prod]
  simp only [lift_id]
  exact (mul_le_mul' (M.function_size (mk_nat.trans_lt M.unc) (mk_ord_toType κ).le)
    M.description_small.le).trans_eq (mul_eq_self M.unc.le)

theorem bounded_support (e : P κ ↪ Stage κ) (b : B κ) :
    ∃ i : Stage κ, ∀ a : B κ, (∀ p, e p < i → cone p ≤ b → cone p ≤ a) → b ≤ a := by
  by_contra! bad
  have aux (i) : ∃ p, cone p ≤ b ∧ ∀ q, e q < i → cone q ≤ b → ¬ Compatible p q := by
    obtain ⟨a,ha,l⟩ := bad i
    have nz : b ⊓ aᶜ ≠ ⊥ := fun h => l (by
      simpa using le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ nz
    refine ⟨p,hp.trans inf_le_left,fun q hq qb c => cone_compat.mpr c (bot_unique ?_)⟩
    exact (inf_le_inf (hp.trans inf_le_right) (ha q hq qb)).trans_eq compl_inf_eq_bot
  choose f hf anti using aux
  obtain ⟨i,h⟩ := M.many_compatible f
  obtain ⟨j,⟨r,ri,rj⟩,l⟩ := (h.and (M.high (e (f i)))).exists
  exact anti j (f i) l (hf _) ⟨r,rj,ri⟩

theorem algebra_size : #(B κ) ≤ κ := by
  obtain ⟨e⟩ := M.iteration_size.trans_eq (mk_ord_toType κ).symm
  choose k hk using M.bounded_support e
  let bits (b : B κ) : Σ i : Stage κ, Set (Iio i) :=
    ⟨k b,{x | ∃ p, e p = x.val ∧ cone p ≤ b}⟩
  let decode (u : Σ i : Stage κ, Set (Iio i)) : Set (Stage κ) := Subtype.val '' u.2
  have le (b a : B κ) (eq : bits b = bits a) : b ≤ a := by
    refine hk b a (fun p l h => ?_)
    have m : e p ∈ decode (bits b) := ⟨⟨_,l⟩,⟨p,rfl,h⟩,rfl⟩
    rw [eq] at m
    obtain ⟨_,⟨q,u,v⟩,r⟩ := m
    rwa [← e.injective (u.trans r)]
  have inj : Function.Injective bits := fun _ _ h => le_antisymm (le _ _ h) (le _ _ h.symm)
  exact (mk_le_of_injective inj).trans (M.sigma_size fun i => by
    rw [mk_set]; exact M.limit.isStrongPrelimit (initial i))

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
