import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Sections

/-! # Coding a level and its two actual operations by one element

Packing all four coordinates together is essential. A different
choice of shift for each coordinate would not preserve evaluation.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M) in
private set_predicate TwoInputs / twoInputs_m (z) in M using e :=
  ⟪∃ a ∈ z, ∃ x ∈ a, ∃ y ∈ a, kpair0_sat_l(z,x,y)⟫

set_predicate PackedWindow / packedWindow_m (z X G F p) in M :=
  ⟪∃ a b, KPair_d(a,X,p) ∧ KPair_d(b,G,F) ∧ KPair_d(z,a,b)⟫

variable (k : M.Models KP) in
set_predicate TraceCode / traceCode_m (s μ ξ l B z) in M using k,k.1 :=
  ⟪∃ X G F p, PackedWindow(z,X,G,F,p) ∧ rd_closed_sat_l(X) ∧ μ ⊆ X ∧ p ∈ X ∧
    Fn0_d(X,X,G) ∧ Fn0_d(X,X,F) ∧ ClubTrace(X,G,F,s,μ,p,ξ,l,B)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {P Q f g : M.Domain}
variable (m : Ra_delta_map_d k P Q g)


variable {a b : M.Domain}

private theoremₛ twoInputs_iff : TwoInputs (M := M) z ↔ ∃ x y, KPair_d M z x y := by
  constructor
  · rintro ⟨_,_,x,_,y,_,h⟩
    exact ⟨x,y,h⟩
  rintro ⟨x,y,h⟩
  have hh := h
  haveₛ⟨_,t,_,ht,hz⟩ := hh
  exact ⟨t,(hz _).mpr (.inr rfl),x,(ht x).mpr (.inl rfl),y,(ht y).mpr (.inr rfl),h⟩

include m in
theoremₛ pull_pair (cp : Rd_closed_d P)
    (ab : Rd_entry_d a b g) (tag : KPair_d M b U V) :
    ∃ x y, KPair_d M a x y ∧ Rd_entry_d x U g ∧ Rd_entry_d y V g := by
  have test : TwoInputs (M := M) a ↔ TwoInputs (M := M) b := by
    let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
    let φ := twoInputs_m (.newest : Term 1)
    have dp : φ.IsDelta0 :=
      .existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))
    have r x : Formula.satisfies (ρ x) φ ↔ TwoInputs (M := M) x := twoInputs_sat_l Z.1 ..
    exact (r a).symm.trans ((m.delta dp (twoInputs_m_freeClosed _ rfl) (ρ a) (ρ b)
      (fun _ => ab)).trans (r b))
  haveₛ⟨x,y,h⟩ := twoInputs_iff.mp (test.mpr (twoInputs_iff.mpr ⟨U,V,tag⟩))
  haveₛ⟨xp,yp⟩ := cp.unpair_l k (m.inject.1.input_mem_of_pairMember ab) h
  haveₛ⟨u,_,xu⟩ := m.inject.1.2.2 x xp
  haveₛ⟨v,_,yv⟩ := m.inject.1.2.2 y yp
  have tag' : KPair_d M b u v := by
    transferₛ from h via m.delta using [ab,xu,yv,kpair0_delta_l] reading kpair0_sat_l
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  exact ⟨x,y,h,xu,yv⟩

include m in
theoremₛ pull_packed (cp : Rd_closed_d P) (ab : Rd_entry_d a b g)
    (tag : PackedWindow (M := M) b Y R T q) :
    ∃ X G F p, PackedWindow (M := M) a X G F p ∧ Rd_entry_d X Y g ∧ Rd_entry_d G R g ∧
      Rd_entry_d F T g ∧ Rd_entry_d p q g := by
  haveₛ⟨_,_,h,t,r⟩ := tag
  haveₛ⟨u,v,s,uu,vv⟩ := pull_pair Z m cp ab r
  haveₛ⟨X,p,tag₁,xy,pq⟩ := pull_pair Z m cp uu h
  haveₛ⟨G,F,tag₂,gr,ft⟩ := pull_pair Z m cp vv t
  exact ⟨X,G,F,p,⟨u,v,tag₁,tag₂,s⟩,xy,gr,ft,pq⟩

include Z
theoremₛ pack_window (cp : Rd_closed_d P) (xp : M.mem X P) (gp : M.mem G P)
    (fp : M.mem F P) (pp : M.mem p P) : ∃ z, M.mem z P ∧ PackedWindow (M := M) z X G F p := by
  haveₛ⟨a,ap,ha⟩ := cp.pair_l k xp pp
  haveₛ⟨b,bp,hb⟩ := cp.pair_l k gp fp
  haveₛ⟨z,zp,hz⟩ := cp.pair_l k ap bp
  exact ⟨z,zp,a,b,ha,hb,hz⟩

theoremₛ TraceCode.unique (r : TraceCode (M := M) s μ ξ l A z) (t : TraceCode (M := M) s μ ξ l B z) : A = B := by
  haveₛ⟨_,_,_,_,⟨_,_,ax,bx,tag⟩,_,_,_,_,_,u⟩ := r
  haveₛ⟨_,_,_,_,⟨_,_,ay,by',tag'⟩,_,_,_,_,_,v⟩ := t
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ax ay
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M bx by'
  exact u.unique Z v

end InfinitaryCombinatorics.DoddJensen.Guessing
