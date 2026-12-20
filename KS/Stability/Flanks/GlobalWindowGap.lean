import KS.Stability.Flanks.ExteriorRoom
open Set
namespace KS.Stability

/-- All coarse trajectories, including those outside the finite patch, stay
separated from the representative on a window which visits the receiver. -/
theorem macro_flank_global_window_gap {V T C W c : ℝ} (V1 : 1≤V) (tp : 0<T)
    (cp : 0≤C) (width : W≤V*T) (m : ℕ) (ml : V^(1/24000:ℝ)/2≤(m:ℝ))
    (I : Finset ℤ) (Y : ℤ→ℝ→ℝ) :
    let step:=T*V^(1-1/12000:ℝ)
    let ds:=(m:ℝ)*step
    let J:=(Finset.Icc ⌈(c-(C+9)*(V*T))/ds⌉ ⌊(c+(C+9)*(V*T))/ds⌋).filter (fun k=>k*(m:ℤ)∈I)
    let Z:=fun k=>Y (k*(m:ℤ))
    (∀ i∈I,Y i 0=(i:ℝ)*step ∧ ∀ u∈Icc 0 (2*T),|Y i u-Y i 0|≤V*u) →
    ∀ a b : ℤ,a∈J → ∀ t∈Icc 0 (2*T),|Z a t-c|≤C*(V*T) →
    ∀ u∈Icc 0 (2*T),(∀ k∈J,Z k u=Z a u ↔ k∈Icc a b) →
    (∀ k∈J,k∉Icc a b → 3*W< |Z k u-Z a u|) →
    ∀ i∈I,i%(m:ℤ)=0 → Y i u=Z a u ∨ 3*W< |Y i u-Z a u| := by
  intro step ds J Z grid a b ha t ht core u hu group gap i hi div
  obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero div
  have eq : k*(m:ℤ)=i:=by simpa [mul_comm] using hk.symm
  rw [←eq] at hi ⊢
  by_cases inside : k∈J
  · by_cases member : k∈Icc a b
    · exact Or.inl ((group k inside).mpr member)
    · exact Or.inr (gap k inside member)
  · have ext:=macro_flank_exterior_room V1 tp cp width m ml I Y grid
        (a*(m:ℤ)) (Finset.mem_filter.mp ha).2 t ht core
    exact Or.inr (ext.2 k hi inside u hu)
end KS.Stability

