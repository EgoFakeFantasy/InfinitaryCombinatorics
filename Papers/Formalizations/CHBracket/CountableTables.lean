import Formalizations.CHBracket.RowFamilies
import Formalizations.CHBracket.LocalConditions

/-!
# Countable arrays of lists

Inaccessibility allows an enumeration of all countable lists of
addresses. This simultaneously bounds all countable combinations
of the listed rows.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
open Cardinal
variable {κ : Cardinal.{0}}

namespace Hull
variable {A B C I J : Type} {M : Hull κ}
variable {v : I → Stage κ → A} {w : I → Stage κ → B}

class Arrays (M : Hull κ) : Prop where
  stages : M.Enumerates (Stage κ)
  lists : M.Enumerates (ℕ → Stage κ)
  nat : M.Enumerates ℕ
  atNat : M.Allows₂ (fun (u : ℕ → Stage κ) n => u n)
  tuple : M.Collects (fun a : ℕ → Stage κ => a)

theorem arrays (M : Hull κ) : ∀ᶠ N in fine M.inaccessible, N.Arrays := by
  have h := M.inaccessible
  have a := (mk_ord_toType κ).le
  have l := M.function_size (mk_nat.trans_lt M.unc) a
  let n : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne h.ne_zero)
  filter_upwards [enumerates h a,enumerates h l,enumerates h (mk_nat.trans_le M.unc.le),
    fine_map₂ h l (mk_nat.trans_le M.unc.le) (fun (u : ℕ → Stage κ) i => u i),
    fine_collect (I := ℕ) h a id] with N u v w e t
  exact ⟨u,v,w,e,t⟩

variable [OrderBot (Stage κ)] [M.Prepared] [M.Arrays]
variable {V : ℕ → I → Stage κ → Stage κ}

theorem Listed.tuples (h : ∀ n, M.Listed (V n)) :
    M.Listed (fun x i n => V n x i) := by
  unfold Listed at h
  choose d F g e using h
  obtain ⟨u,t,onto⟩ := (Arrays.lists (M := M)).onto
  choose z hz using fun x => onto (fun n => d n x)
  have good (n) : (fun k => u k n) ∈ M.S :=
    (Prepared.stage _).mp (Arrays.atNat t (M.fixed n))
  refine ⟨z,fun k i n => F n (u k n) i,?_,?_⟩
  · exact Arrays.tuple (fun n => flatten M.inaccessible (fun k i => F n (u k n) i))
      (fun n => (g n).diagonal (good n))
  intro x
  funext i n
  change F n (u (z x) n) i = V n x i
  rw [hz]
  exact congrFun (e n x) i

theorem Represented.tuples (h : ∀ n, M.Represented (V n)) :
    M.Represented (fun x i n => V n x i) := by
  unfold Represented at h
  choose u t e using h
  exact ⟨_,Listed.tuples t,fun x => (M.all_countable fun n => e n x).mono fun _ => funext⟩

theorem Represented.atNat (h : ∀ n, M.Represented (V n)) (n : I → ℕ) :
    M.Represented (fun x i => V (n x) x i) :=
  (Represented.tuples h).map₂ (g := fun (u : ℕ → Stage κ) n => u n)
    (Arrays.nat.constants n).rep (Arrays.atNat (M := M))

theorem Represented.combine {F : ℕ → Stage κ → Stage κ → Stage κ} (g : ∀ n, M.Grid (F n))
    (d : I → ℕ) (k : I → Stage κ) : M.Represented (fun x i => F (d x) (k x) i) :=
  Represented.atNat (fun n => ((g n).listed.subst k).rep) d

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
