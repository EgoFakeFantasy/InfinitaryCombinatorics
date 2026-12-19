import MicroRud
import YesMetaZFC.SetTheory.KP.OrdinalLimit

/-! # Rudimentary closure at limit stages

Every finite tuple from a union occurs in one earlier level. Moving
up five successors still stays below the limit, so every limit
strictly above ω is closed under the complete upstream basis. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q h o G H J K O S γ δ η ξ  : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF}

theoremₛ Layer_d.join (l : Layer_d (pairs Z) ω γ U L) (r : Layer_d (pairs Z) ω δ V N)
    (hw : M.IsOmega ω) :
    ∃ ξ X R, Layer_d (pairs Z) ω ξ X R ∧ (ξ = γ ∨ ξ = δ) ∧
      M.MemberSubset U X ∧ M.MemberSubset V X := by
  rcases l.compare r hw with ⟨_,rfl,_⟩|⟨d,_⟩|⟨d,_⟩
  · exact ⟨_,_,_,l,.inl rfl,sub_id _,sub_id _⟩
  · exact ⟨_,_,_,r,.inr rfl,(l.grows r hw d).1,sub_id _⟩
  exact ⟨_,_,_,l,.inl rfl,sub_id _,(r.grows l hw d).1⟩

theoremₛ Layer_d.raise (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal δ) (d : M.mem γ δ) :
    ∃ ξ X R, M.mem ξ δ ∧ Layer_d (pairs Z) ω ξ X R ∧ Inc Z ω U X := by
  obtain ⟨ξ,X,R,s,r,n,_⟩ := l.after (hw.isOrdinal (ZF.modelsKP Z))
  obtain ⟨η,e,f⟩ := lim.2.2 _ d
  have t := lim.1.mem e
  have sub : M.MemberSubset ξ η := fun x h =>
    ((succ_iff Z s x).mp h).elim (t.transitive _ f _) fun k => k.symm ▸ f
  exact ⟨ξ,X,R,sub_lt Z r.ord sub e lim.1,r,hw,l.tr hw,n.sub Z hw (l.stage hw),
    (l.stage hw).2.2.1,n⟩

theoremₛ Layer_d.rud (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω)
    (wg : M.mem ω γ) (lim : M.IsLimitOrdinal γ) : Rd_closed_d U := by
  intro k a b c au bu cu y f
  have h := l.limit (hw.isOrdinal (ZF.modelsKP Z)) wg lim
  obtain ⟨_,_,_,d,v,av⟩ := (h.points _).mp au
  obtain ⟨_,_,_,e,r,br⟩ := (h.points _).mp bu
  obtain ⟨_,_,_,t,w,cw⟩ := (h.points _).mp cu
  obtain ⟨δ,_,_,q,p,sub₁,sub₂⟩ := v.join r hw
  have dg : M.mem δ γ := p.elim (fun a => a.symm ▸ d) fun a => a.symm ▸ e
  obtain ⟨ξ,_,_,s,u,sub₃,sub₄⟩ := q.join w hw
  have xg : M.mem ξ γ := u.elim (fun a => a.symm ▸ dg) fun a => a.symm ▸ t
  obtain ⟨_,_,_,i₁,l₁,n₁⟩ := s.raise hw lim xg
  obtain ⟨_,_,_,i₂,l₂,n₂⟩ := l₁.raise hw lim i₁
  obtain ⟨_,_,_,i₃,l₃,n₃⟩ := l₂.raise hw lim i₂
  obtain ⟨_,_,_,i₄,l₄,n₄⟩ := l₃.raise hw lim i₃
  obtain ⟨_,_,_,i₅,l₅,n₅⟩ := l₄.raise hw lim i₄
  exact h.sub i₅ l₅ _ (n₁.rud n₂ n₃ n₄ n₅ (sub₃ a (sub₁ a av)) (sub₃ b (sub₂ b br))
    (sub₄ c cw) k f)

theoremₛ Layer_d.enclose (l : Layer_d (pairs Z) ω γ U L) (hw : M.IsOmega ω) :
    ∃ δ V N, Layer_d (pairs Z) ω δ V N ∧ M.mem U V ∧ Rd_closed_d V := by
  obtain ⟨δ,m,d⟩ := kp_ordinal_limit_above_l (ZF.modelsKP Z) (ZF.separates_l Z) hw l.ord
  have wd := sub_lt Z (hw.isOrdinal (ZF.modelsKP Z)) l.1 d m.1
  obtain ⟨V,N,r⟩ := layer_ex Z m.1 (m.1.transitive _ wd)
  exact ⟨δ,V,N,r,l.mem r hw d,r.rud hw wd m⟩


end InfinitaryCombinatorics.Jensen.Fine
