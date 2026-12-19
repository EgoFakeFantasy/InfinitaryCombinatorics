import MorassSmall

/-! # Counting arrows by their image cuts

The cut is the downward closure of the image, possibly the whole
target. Fix a reference arrow f into that cut. For every g with this
same cut choose a common final factor with f. At any given middle
row, the first leg of g determines it, even if the final factor is
not unique. No last point of either domain is required.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Cut_d / imageCut_m (b f) in M :=
  ⟪∀ y, y ∈ b ↔ ∃ x z, rd_entry0_sat_l(x,z,f) ∧ (y ∈ z ∨ Same_d(y,z))⟫

set_predicate By_d / factorBy_m (i k A B f p g) in M :=
  ⟪∃ q t, rd_entry0_sat_l(i,q,B) ∧ rd_entry0_sat_l(k,t,A) ∧
    Product_d(q,t,f) ∧ Product_d(p,t,g)⟫

set_predicate Via_d / via_m (D i A f k g) in M :=
  ⟪i ∈ k ∧ ∃ v B p, Cell_d(D,k,v,B) ∧ rd_entry0_sat_l(i,p,B) ∧ By_d(i,k,A,B,f,p,g)⟫

theoremₛ fibre_ex (Z : M.Models ZF) (A i : M.Domain) :
    ∃ F, Fibre_d A i F := by
  obtainₛ T, t := ⟪⋃A⟫
  obtainₛ R, r := ⟪⋃T⟫
  obtainₛ F, a := ⟪f ∈ R | rd_entry0_sat_l(i,f,A)⟫
  exact ⟨F,fun f => (a f).trans ⟨And.right,fun e => ⟨(rd_entry_bound_l t r e).2,e⟩⟩⟩

theoremₛ Arrow_d.cut (r : Arrow_d u w f) (Z : M.Models ZF) (o : M.IsOrdinal w)
    (s : M.SuccessorOf v w) : ∃ b, M.mem b v ∧ Cut_d b f := by
  obtainₛ b, a := ⟪y ∈ w | ∃ x z, rd_entry0_sat_l(x,z,f) ∧ (y ∈ z ∨ Same_d(y,z))⟫
  have c : Cut_d b f := by
    refine fun y => (a y).trans ⟨And.right,fun t => ⟨?_,t⟩⟩
    obtain ⟨x,z,e,l⟩ := t
    have zw := (r.fn.bound_l e).2
    exact l.elim (o.transitive _ zw _) fun h => h.symm ▸ zw
  have bw : M.MemberSubset b w := fun y m => ((a _).mp m).1
  have tr : M.TransitiveSet b := by
    intro y m t ty
    obtain ⟨x,z,e,l⟩ := (c y).mp m
    refine (c t).mpr ⟨x,z,e,.inl ?_⟩
    exact l.elim (fun yz => (o.mem (r.fn.bound_l e).2).transitive _ yz _ ty)
      (fun h => h ▸ ty)
  have bo := KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr (fun _ e => o.mem (bw _ e))
  refine ⟨b,(s b).mpr ?_,c⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) bo o with eq|m|m
  · subst b; exact .inr fun _ => Iff.rfl
  · exact .inl m
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) w (bw _ m)).elim

theoremₛ Arrow_d.ext (r : Arrow_d u w f) (Z : M.Models ZF) (s : Arrow_d u w g)
    (step : ∀ x y z, Rd_entry_d x y f → Rd_entry_d x z g → y = z) : f = g := by
  apply Z.1.eq_of_same_members
  have fg := relation_subset Z (fn0_function_l (ZF.modelsKP Z) r.fn).1.1
    (B := g) (fun x y a => by
      obtain ⟨z,d⟩ := s.get (r.fn.bound_l a).1
      exact (step _ _ _ a d).symm ▸ d)
  have gf := relation_subset Z (fn0_function_l (ZF.modelsKP Z) s.fn).1.1
    (B := f) (fun x y a => by
      obtain ⟨z,d⟩ := r.get (s.fn.bound_l a).1
      exact (step _ _ _ d a) ▸ d)
  exact fun x => ⟨fg x,gf x⟩

theoremₛ By_d.unique (m : By_d i k A B f p g) (n : By_d i k A B f p h)
    (Z : M.Models ZF) (a : Cell_d D i u C) (e : Cell_d D k v B)
    (ik : M.mem i k) (kj : M.mem k j) (ij : M.mem i j)
    (rk : Row_d D k v B) (rj : Row_d D j w A)
    (ag : Agree_d k A) (mf : Rd_entry_d i f A)
    (mg : Rd_entry_d i g A) (mh : Rd_entry_d i h A)
    (mp : Rd_entry_d i p B) (cf : Cut_d b f) (cg : Cut_d b g) : g = h := by
  obtain ⟨q,t,iq,kt,qf,pg⟩ := m
  obtain ⟨r,s,ir,ks,rf,ph⟩ := n
  have l := rj.map kj e kt
  have l' := rj.map kj e ks
  have z := rk.map ik a mp
  apply (rj.map ij a mg).ext Z (rj.map ij a mh)
  intro x y y' xy xy'
  obtain ⟨d,xd,dy⟩ := pg.read z l (rj.map ij a mg) xy
  obtain ⟨d',xd',dy'⟩ := ph.read z l' (rj.map ij a mh) xy'
  obtain rfl := z.eq xd xd'
  obtain ⟨x',v',xv,hv⟩ := (cf y).mp ((cg y).mpr ⟨x,y,xy,.inr rfl⟩)
  obtain ⟨u',xu,uv⟩ := qf.read (rk.map ik a iq) l (rj.map ij a mf) xv
  obtain ⟨w',xw,wv⟩ := rf.read (rk.map ik a ir) l' (rj.map ij a mf) xv
  obtain ⟨rfl,prefixEq⟩ := ag _ _ _ _ _ kt ks uv wv
  rcases hv with less|rfl
  · exact l'.eq (prefixEq _ ((l.strict dy uv).mpr less) _ dy) dy'
  obtain rfl := l.inj Z rk.1 dy uv
  exact l'.eq wv dy'

end InfinitaryCombinatorics.Jensen.Morass
