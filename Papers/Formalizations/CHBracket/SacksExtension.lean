import Formalizations.CHBracket.SacksNames

/-!
# Extending a chart by a given continuous perfect family

This adds the one new Sacks coordinate with no new collapse values.
Restriction to the old cut is literal equality.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}
  {H : Type} [Preorder H] {Y : Type}
open Plan

namespace Half
variable {i : Λ} {p q : Plan D t} {a b : Half D i t}

open Trees
variable [WellFoundedLT Λ] (r : Plan D (↑i : WithTop Λ)) (F : Fibre (↑i : WithTop Λ))

def grow (x : A Λ) : A Λ := Function.update (r.f x) i (F.f x (x i))

theorem grow_chart : ChartMap (grow r F) where
  toTri := by
    apply Tri.build
    · refine continuous_pi fun j => ?_
      by_cases e : j = i
      · subst j
        simp only [grow,Function.update_self]
        exact F.cont.comp (continuous_id.prodMk (continuous_apply i))
      simp only [grow,Function.update_of_ne e]
      exact (continuous_apply _).comp r.chart.cont
    intro j x y e
    by_cases h : j = i
    · subst j
      have k := F.early x y (fun j l => e j (WithTop.coe_lt_coe.mp l))
      simp only [grow,Function.update_self,k]
      exact (F.inj _).eq_iff
    simp only [grow,Function.update_of_ne h]
    exact r.chart.fiber e
  lip := by
    intro x y j n e a
    by_cases h : j = i
    · subst j
      have k := F.early x y (fun j l => e j (WithTop.coe_lt_coe.mp l))
      simp only [grow,Function.update_self,k]
      exact F.lip _ a
    simp only [grow,Function.update_of_ne h]
    exact r.chart.lip e a

def extend (l : (i : WithTop Λ) < t) : Half D i t :=
  ⟨{ supp := insert i r.supp
     small := r.small.insert _
     bounded := fun j h => h.elim (fun e => e.symm ▸ l) (fun k => (r.bounded j k).trans l)
     f := grow r F
     chart := grow_chart r F
     fixed := fun j e x => (Function.update_of_ne (fun h => e (.inl h)) _ _).trans
       (r.fixed j (fun k => e (.inr k)) x)
     dom := r.dom
     count := r.count
     active := fun _ h => .inr (r.active _ h)
     pay := r.pay
     unused := r.unused
     early := r.early
     flat := r.flat },
   fun ν e => lt_irrefl (↑i : WithTop Λ) (r.bounded i (r.active (i,ν) e))⟩

variable (l : (i : WithTop Λ) < t)

theorem extend_base : (extend r F l).val.cut i = r := by
  apply Plan.ext
  · ext j
    exact ⟨fun h => h.1.resolve_left (WithTop.coe_lt_coe.mp h.2).ne,
      fun h => ⟨.inr h,r.bounded _ h⟩⟩
  · funext x j
    by_cases e : (j : WithTop Λ) < i
    · rw [cut_f _ e]
      exact Function.update_of_ne (WithTop.coe_lt_coe.mp e).ne _ _
    simp only [cut,trim,ite_eq_right e,r.fixed j (fun h => e (r.bounded j h)) x]
  · ext a
    exact ⟨And.left,fun h => ⟨h,r.bounded _ (r.active _ h)⟩⟩
  funext j ν x
  by_cases e : (j : WithTop Λ) < i
  · rw [cut_pay _ e]
    rfl
  exact (congrFun (ite_eq_right e) x).trans
    (r.unused j ν (fun h => e (r.bounded _ (r.active (j,ν) h))) x).symm

theorem extend_fibre : fibre (extend r F l) = F := by
  have eq : (fibre (extend r F l)).f = F.f := by
    funext x z
    change grow r F (Function.update x i z) i = F.f x z
    simp only [grow,Function.update_self]
    rw [F.early _ x (fun j k => Function.update_of_ne (WithTop.coe_lt_coe.mp k).ne _ _)]
  have inj : Function.Injective (Fibre.f (s := (↑i : WithTop Λ))) := by
    rintro ⟨f,h₁,h₂,h₃,h₄⟩ ⟨g,k₁,k₂,k₃,k₄⟩ e
    change f = g at e
    subst g
    rfl
  exact inj eq

theorem extend_name : sacksName (extend r F l) = F.name (through D i) r := by
  rw [sacksName,extend_base,extend_fibre]

end Half

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
