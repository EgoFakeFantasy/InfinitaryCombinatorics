import MorassTwoTowerLimits

/-! # Prescribing upper successors throughout a tower

A request table P need not be functional. Read each entry at j
as a desired critical level and an entrance graph. Prefer a legal
pair. If only a requested level is usable take the inclusion there.
If no requested level is usable take the inclusion at zero.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate LegalEntry_d / morassTwoLegalEntry_m (P D j a) in M :=
  ⟪∃ i t, Cell_d(P,j,i,t) ∧ Map_d(D,i,a,t)⟫

set_predicate HasCut_d / morassTwoHasCut_m (P j a) in M :=
  ⟪∃ i ∈ a, ∃ t, Cell_d(P,j,i,t)⟫

set_predicate Preferred_d / morassTwoPreferred_m (P D j a i t) in M :=
  ⟪Map_d(D,i,a,t) ∧
    (Cell_d(P,j,i,t) ∨
      (¬ LegalEntry_d(P,D,j,a) ∧
        ((∃ r, Cell_d(P,j,i,r)) ∨ (Formula.satisfies_isEmpty_iff(i) ∧ ¬ HasCut_d(P,j,a))) ∧
        ∀ x, Label_d(D,i,x) → rd_entry0_sat_l(x,x,t)))⟫

set_predicate EntranceAt_d / morassTwoEntranceAt_m (P D U j k a b) in M :=
  ⟪∃ i t m, Preferred_d(P,D,j,a,i,t) ∧ Leg_d(U,j,k,m) ∧
    Right_d(D,a,b,i,m) ∧ First_d(D,i,t,m)⟫

theoremₛ Preferred_d.request (p : Preferred_d P D j a i t) (req : LegalEntry_d P D j a) :
    Cell_d P j i t := p.2.elim id fun h => (h.1 req).elim

theoremₛ Preferred_d.cut (p : Preferred_d P D j a i t) (req : HasCut_d P j a) :
    ∃ r, Cell_d P j i r := by
  rcases p.2 with h|⟨_,h,_⟩
  · exact ⟨_,h⟩
  exact h.elim id fun e => (e.2 req).elim

theoremₛ Preferred_d.copy (p : Preferred_d P D j a i t)
    (cp : LowerCopy Z D E N) (an' : M.mem a N) : Preferred_d P E j a i t := by
  refine ⟨cp.leg an' p.1,?_⟩
  rcases p.2 with q|⟨n,c,v⟩
  · exact .inl q
  refine .inr ⟨?_,c,fun _ l => v _ (cp.back.label (cp.ord.transitive _ an' _ p.1.1) l)⟩
  rintro ⟨_,_,m,h⟩
  exact n ⟨_,_,m,cp.back.leg an' h⟩

theoremₛ Tower_d.preferred (s : Tower_d (pairs Z) κ D N U H j a)
    (ok : M.IsOrdinal κ) (P : M.Domain) : ∃ i t, Preferred_d P D j a i t := by
  by_cases ex : LegalEntry_d P D j a
  · obtain ⟨_,_,m,h⟩ := ex
    exact ⟨_,_,h,.inl m⟩
  obtain ⟨ak,na,d,_,_,hj,old,⟨_,c⟩,_⟩ := s
  have oa := ok.mem ak
  have st : Stage Z D N := ⟨KP.successor_isOrdinal (ZF.modelsKP Z) oa na,d⟩
  have cut : ∃ i, M.mem i a ∧ ((∃ t, Cell_d P j i t) ∨
      (∀ x, ¬ M.mem x i) ∧ ¬ HasCut_d P j a) := by
    by_cases h : HasCut_d P j a
    · obtain ⟨_,m,r⟩ := h
      exact ⟨_,m,.inl r⟩
    obtain ⟨i,ia,n⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      (old.2 _ hj.predecessor_mem _ _ c).2.1
    exact ⟨i,ia,.inr ⟨fun _ m => n _ (oa.transitive _ ia _ m) m,h⟩⟩
  obtain ⟨i,ia,q⟩ := cut
  have ih := st.down na.predecessor_mem ia
  obtain ⟨_,_,ci⟩ := st.cell ih
  obtain ⟨_,l,f⟩ := st.fixed_map (Initial.inclusions st) na.predecessor_mem ia ci
  exact ⟨_,_,l,.inr ⟨ex,q,fun _ lab => f _ (st.point ih ci lab)⟩⟩

theoremₛ TowerStep_d.entranceAt (q : TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m)
    (ok : M.IsOrdinal κ) (s : Tower_d (pairs Z) κ D N U H j a)
    (p : Preferred_d P D j a i t) : EntranceAt_d P E T j H a b := by
  obtain ⟨ak,na,_⟩ := s
  obtain ⟨⟨_,_,_,_,_,keep,_,_,_,rt,fst⟩,_,⟨_,_,_,leg,_⟩,_⟩ := q
  have cp : LowerCopy Z D E N :=
    ⟨KP.successor_isOrdinal (ZF.modelsKP Z) (ok.mem ak) na,keep⟩
  exact ⟨i,t,m,p.copy cp na.predecessor_mem,leg,rt,fst⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
