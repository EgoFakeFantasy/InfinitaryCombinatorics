import MorassBranching

/-! # Comparing cofinal prescriptions before filling their missing rows

The comparison test uses only specified points. Cofinally many
rectangles based at one common row suffice, since every intermediate
pair is forced by factoring through that row.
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

set_predicate Prescription_d / prescription_m (D h A) in M :=
  ⟪(∀ i x, rd_entry0_sat_l(i,x,A) → i ∈ h ∧ Pt_d(D,i,x)) ∧
    (∀ i ∈ h, ∃ j, i ∈ j ∧ ∃ y, rd_entry0_sat_l(j,y,A)) ∧
    ∀ i x j y, i ∈ j → rd_entry0_sat_l(i,x,A) → rd_entry0_sat_l(j,y,A) →
      Edge_d(D,i,x,j,y)⟫

set_predicate Follows_d / follows_m (A p) in M :=
  ⟪∀ i x, rd_entry0_sat_l(i,x,A) → rd_entry0_sat_l(i,x,p)⟫

set_predicate Apart_d / apart_m (D h A B) in M :=
  ⟪∃ i x a, rd_entry0_sat_l(i,x,A) ∧ rd_entry0_sat_l(i,a,B) ∧ x ∈ a ∧
    ∀ j ∈ h, ∃ k y b, j ∈ k ∧ rd_entry0_sat_l(k,y,A) ∧ rd_entry0_sat_l(k,b,B) ∧
      Rect_d(D,i,x,a,k,y,b)⟫

theoremₛ Prescription_d.guide (r : Prescription_d D h A)
    (ctx : Stage Z D h) : Guide Z D h A :=
  ⟨ctx,fun {_ _} e => r.1 _ _ e,r.2.1,fun {_ _ _ _} => r.2.2 _ _ _ _⟩

theoremₛ Prescription_d.unique (r : Prescription_d D h A)
    (ctx : Stage Z D h) (hp : Path_d D h p) (hq : Path_d D h q)
    (m : Follows_d A p) (n : Follows_d A q) : p = q := by
  apply hp.final ctx hq
  intro i ih
  obtain ⟨j,ij,y,e⟩ := r.2.1 i ih
  exact ⟨j,ij,y,m _ _ e,n _ _ e⟩

theoremₛ Apart_d.compare (r : Apart_d D h A B)
    (ctx : Stage Z D h) (hp : Path_d D h p) (hq : Path_d D h q)
    (m : Follows_d A p) (n : Follows_d B q) : Below_d D p q := by
  obtain ⟨i,x,a,s,t,l,cof⟩ := r
  refine ⟨i,x,a,m i x s,n i a t,l,?_⟩
  intro j y b ij jy jb
  obtain ⟨k,_,_,jk,e,f,c⟩ := cof j (hp.idx jy)
  have v := m _ _ e
  have w := n _ _ f
  have kh := hp.idx v
  obtain ⟨_,_,d,u⟩ := ctx.rect_chain kh ij jk c
  obtain rfl := ctx.uniq kh u.left (hp.edge jk jy v)
  obtain rfl := ctx.uniq kh u.right (hq.edge jk jb w)
  exact d

end InfinitaryCombinatorics.Jensen.Morass
