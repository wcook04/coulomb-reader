// The site's mark: two black strands that cross beside a red one, as in the diagrams of the KLRW category.
export function SiteMark() {
  return (
    <svg className="sitemark" viewBox="0 0 32 32" aria-hidden="true" fill="none" strokeWidth="3.2" strokeLinecap="round">
      <path d="M25.5 4v24" stroke="var(--red-point)" /><path d="M5 4c0 11 12.5 13 12.5 24" stroke="var(--ink)" /><path d="M17.5 4c0 11-12.5 13-12.5 24" stroke="var(--ink)" />
    </svg>
  );
}
